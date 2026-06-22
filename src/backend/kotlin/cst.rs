/// Region markers for the Kotlin CST section.
pub const CST_REGION_START: &str = "// <ehwaz:region cst:start>";
pub const CST_REGION_END: &str = "// <ehwaz:region cst:end>";

/// Generate the Kotlin CST section: `ParseError`, `ParseResult`, `CstNode`, `Cst`.
pub fn generate_cst_section() -> String {
    "data class ParseError(val message: String, val span: Span)\n\n\
     sealed class ParseResult<out T> {\n\
     \x20   data class Ok<out T>(val value: T) : ParseResult<T>()\n\
     \x20   data class Err(val error: ParseError) : ParseResult<Nothing>()\n\
     }\n\n\
     inline fun <T> ParseResult<T>.getOrElse(onFailure: (ParseError) -> T): T {\n\
     \x20   return when (this) {\n\
     \x20       is ParseResult.Ok -> value\n\
     \x20       is ParseResult.Err -> onFailure(error)\n\
     \x20   }\n\
     }\n\n\
     /// Index of a node within a [Cst] arena.\n\
     @JvmInline\n\
     value class NodeId(val value: UInt)\n\n\
     /// A single CST node.\n\
     ///\n\
     /// Child links are stored as a `(childrenStart, childrenLen)` range into the\n\
     /// owning [Cst]'s flat child-index arena rather than as an owned list.\n\
     class CstNode(\n\
     \x20   val kind: String,\n\
     \x20   val token: Token?,\n\
     ) {\n\
     \x20   internal var childrenStart: UInt = 0u\n\
     \x20   internal var childrenLen: UInt = 0u\n\
     \x20   internal fun setChildrenRange(start: UInt, len: UInt) {\n\
     \x20       childrenStart = start\n\
     \x20       childrenLen = len\n\
     \x20   }\n\
     \x20   fun childCount(): Int = childrenLen.toInt()\n\
     }\n\n\
     /// A parsed concrete syntax tree backed by flat arenas.\n\
     ///\n\
     /// All nodes live in a single [nodes] arena and all parent->child links live in\n\
     /// a single [childIndices] arena, so the entire tree is freed in one shot.\n\
     class Cst(\n\
     \x20   private val nodes: List<CstNode>,\n\
     \x20   private val childIndices: List<UInt>,\n\
     \x20   val root: NodeId,
     \x20   val fields: Map<UInt, Map<String, List<UInt>>> = emptyMap(),
     \x20   val ops: List<Pair<String, Token>> = emptyList(),
     ) {\n\
     \x20   fun node(id: NodeId): CstNode = nodes[id.value.toInt()]\n\n\
     \x20   fun kind(id: NodeId): String = nodes[id.value.toInt()].kind\n\n\
     \x20   fun children(id: NodeId): List<NodeId> {\n\
     \x20       val node = nodes[id.value.toInt()]\n\
     \x20       val start = node.childrenStart.toInt()\n\
     \x20       val end = start + node.childrenLen.toInt()\n\
     \x20       return childIndices.subList(start, end).map { NodeId(it) }\n\
     \x20   }\n\
     \x20   fun nodeFields(id: NodeId): Map<String, List<UInt>>? = fields[id.value]\n     }"
        .to_string()
}
