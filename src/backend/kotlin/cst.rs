/// Region markers for the Kotlin CST section.
pub const CST_REGION_START: &str = "// <ehwaz:region cst:start>";
pub const CST_REGION_END: &str = "// <ehwaz:region cst:end>";

/// Generate the Kotlin CST section: `ParseError`, `ParseResult`, `CstNode`, `Cst`.
pub fn generate_cst_section() -> String {
    "data class ParseErrorContext(\n\
     \x20   val lalrState: UInt,\n\
     \x20   val rules: List<String>,\n\
     )\n\n\
     data class ParseError(\n\
     \x20   val message: String,\n\
     \x20   val span: Span,\n\
     \x20   val code: String = \"EHWAZ_PARSE_ERROR\",\n\
     \x20   val found: TokenKind? = null,\n\
     \x20   val expected: List<TokenKind> = emptyList(),\n\
     \x20   val context: ParseErrorContext? = null,\n\
     )\n\n\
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
     /// Payload of a [CstNode]: either a branch with a child-index range or a leaf token.\n\
     sealed class CstNodeData {\n\
     \x20   data class Branch(val childrenStart: UInt, val childrenLen: UInt) : CstNodeData()\n\
     \x20   data class Leaf(val token: Token) : CstNodeData()\n\
     }\n\n\
     /// A single CST node.\n\
     ///\n\
     /// `kind` is a small [NodeKind] discriminator; `data` distinguishes branches\n\
     /// (with a child-index range into the owning [Cst]'s flat arena) from leaves.\n\
     class CstNode(\n\
     \x20   val kind: NodeKind,\n\
     \x20   val data: CstNodeData,\n\
     ) {\n\
     \x20   fun childCount(): Int = when (data) {\n\
     \x20       is CstNodeData.Branch -> data.childrenLen.toInt()\n\
     \x20       is CstNodeData.Leaf -> 0\n\
     \x20   }\n\
     }\n\n\
     /// A parsed concrete syntax tree backed by flat arenas.\n\
     ///\n\
     /// All nodes live in a single [nodes] arena and all parent->child links live in\n\
     /// a single [childIndices] arena, so the entire tree is freed in one shot.\n\
     class Cst(\n\
     \x20   private val nodes: List<CstNode>,\n\
     \x20   private val childIndices: List<UInt>,\n\
     \x20   val root: NodeId,\n\
     \x20   val fields: Map<UInt, Map<String, List<UInt>>> = emptyMap(),\n\
     \x20   val ops: List<Pair<String, Token>> = emptyList(),\n\
     ) {\n\
     \x20   fun node(id: NodeId): CstNode = nodes[id.value.toInt()]\n\n\
     \x20   fun kind(id: NodeId): NodeKind = nodes[id.value.toInt()].kind\n\n\
     \x20   fun children(id: NodeId): List<NodeId> {\n\
     \x20       val node = nodes[id.value.toInt()]\n\
     \x20       return when (val d = node.data) {\n\
     \x20           is CstNodeData.Branch -> {\n\
     \x20               val start = d.childrenStart.toInt()\n\
     \x20               val end = start + d.childrenLen.toInt()\n\
     \x20               childIndices.subList(start, end).map { NodeId(it) }\n\
     \x20           }\n\
     \x20           is CstNodeData.Leaf -> emptyList()\n\
     \x20       }\n\
     \x20   }\n\
     \x20   fun nodeFields(id: NodeId): Map<String, List<UInt>>? = fields[id.value]\n\
     }\n\n\
     data class RecoveryOptions(val maxErrors: Int = 16)\n\n\
     data class ParseReport(val cst: Cst, val errors: List<ParseError>)"
        .to_string()
}
