use std::marker::PhantomData;
use std::ops::{Index, IndexMut};

/// Trait implemented by strongly-typed arena index wrappers.
pub trait Idx: Copy + Eq + std::hash::Hash + Ord + std::fmt::Debug {
    fn index(self) -> usize;
    fn from_index(idx: usize) -> Self;
    fn as_u32(self) -> u32;
}

/// Dense vector-backed arena keyed by a strongly-typed newtype ID.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arena<Id, T> {
    items: Vec<T>,
    _marker: PhantomData<fn() -> Id>,
}

impl<Id, T> Default for Arena<Id, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<Id, T> Arena<Id, T> {
    pub fn new() -> Self {
        Self {
            items: Vec::new(),
            _marker: PhantomData,
        }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            items: Vec::with_capacity(cap),
            _marker: PhantomData,
        }
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    pub fn values(&self) -> &[T] {
        &self.items
    }

    pub fn values_mut(&mut self) -> &mut [T] {
        &mut self.items
    }
}

impl<Id: Idx, T> Arena<Id, T> {
    pub fn alloc(&mut self, value: T) -> Id {
        let idx = self.items.len();
        assert!(idx < u32::MAX as usize, "arena capacity exceeded u32::MAX");
        self.items.push(value);
        Id::from_index(idx)
    }

    pub fn alloc_with(&mut self, f: impl FnOnce(Id) -> T) -> Id {
        let idx = self.items.len();
        assert!(idx < u32::MAX as usize, "arena capacity exceeded u32::MAX");
        let id = Id::from_index(idx);
        let value = f(id);
        self.items.push(value);
        id
    }

    pub fn get(&self, id: Id) -> Option<&T> {
        self.items.get(id.index())
    }

    pub fn get_mut(&mut self, id: Id) -> Option<&mut T> {
        self.items.get_mut(id.index())
    }

    pub fn iter(&self) -> impl Iterator<Item = (Id, &T)> {
        self.items
            .iter()
            .enumerate()
            .map(|(i, v)| (Id::from_index(i), v))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (Id, &mut T)> {
        self.items
            .iter_mut()
            .enumerate()
            .map(|(i, v)| (Id::from_index(i), v))
    }

    pub fn ids(&self) -> impl Iterator<Item = Id> + use<Id, T> {
        (0..self.items.len()).map(Id::from_index)
    }
}

impl<Id: Idx, T> Index<Id> for Arena<Id, T> {
    type Output = T;

    fn index(&self, id: Id) -> &Self::Output {
        &self.items[id.index()]
    }
}

impl<Id: Idx, T> IndexMut<Id> for Arena<Id, T> {
    fn index_mut(&mut self, id: Id) -> &mut Self::Output {
        &mut self.items[id.index()]
    }
}

macro_rules! define_id {
    ($($name:ident),* $(,)?) => {
        $(
            #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
            pub struct $name(pub u32);

            impl $name {
                pub const INVALID: Self = Self(u32::MAX);

                #[inline]
                pub const fn is_valid(self) -> bool {
                    self.0 != u32::MAX
                }
            }

            impl Default for $name {
                fn default() -> Self {
                    Self::INVALID
                }
            }

            impl Idx for $name {
                #[inline]
                fn index(self) -> usize {
                    self.0 as usize
                }

                #[inline]
                fn from_index(idx: usize) -> Self {
                    Self(u32::try_from(idx).expect("arena index fits in u32"))
                }

                #[inline]
                fn as_u32(self) -> u32 {
                    self.0
                }
            }
        )*
    };
}

define_id!(
    FileId,
    RuleId,
    TermId,
    FragmentId,
    ExprId,
    FieldId,
    VariantId,
    NodeKindId,
    OpRuleId,
    TierId,
    OpArmId,
    ProductionId,
    DecisionId,
    StateId,
    ModeId,
    TypeId,
);

impl FieldId {
    /// Sentinel representing an unlabeled syntax child edge.
    pub const NONE: Self = Self(u32::MAX);

    #[inline]
    pub const fn is_none(self) -> bool {
        self.0 == u32::MAX
    }
}
