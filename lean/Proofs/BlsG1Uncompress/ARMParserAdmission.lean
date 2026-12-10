import Proofs.BlsG1Uncompress.ARMMulGeometry

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_mem view_reg)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG2Compress.ARM64 (field_code_view field_read_view field_write_view field_words_view)
open Crypto.BlsFpNeg.ARM64 (readWords)

local notation "Parser" => Crypto.BlsFpFromBytes.StandardARM64.Invocation
local notation "parseScope" => Crypto.BlsFpFromBytes.StandardARM64.scope
local notation "parseInput" => Crypto.BlsFpFromBytes.StandardARM64.inputRegion
local notation "parseOutput" => Crypto.BlsFpFromBytes.StandardARM64.outputRegion
local notation "parseStack" => Crypto.BlsFpFromBytes.StandardARM64.stackRegion

noncomputable def parserView (base : Address) (entry : State) : State :=
  view (parseScope (fromBytesAt base) entry) entry

theorem parser_view_scope (base : Address) (entry : State) :
    parseScope (fromBytesAt base) (parserView base entry) = parseScope (fromBytesAt base) entry := rfl

private theorem parser_code_base (base : Address) (part : Crypto.BlsFpFromBytes.StandardARM64.Image) :
    (imageAt base (.fromBytes part)).base = (codeArea base (.fromBytes part)).base := by
  cases part <;> rfl

private theorem fold_byte_count (chunks : List (Array UInt8)) (initial : Array UInt8) :
    (chunks.foldl (· ++ ·) initial).size = chunks.foldl (fun acc bytes => acc + bytes.size) initial.size := by
  induction chunks generalizing initial with
  | nil => rfl
  | cons bytes chunks next => simp only [List.foldl_cons, next, Array.size_append]

private theorem routine_extent (base : Address) (chunks : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage chunks base).code.length =
      chunks.foldl (fun acc bytes => acc + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, fold_byte_count]

set_option maxRecDepth 16000 in
private theorem parser_code_extent (base : Address) (part : Crypto.BlsFpFromBytes.StandardARM64.Image) :
    (imageAt base (.fromBytes part)).code.length = (codeArea base (.fromBytes part)).bytes := by
  cases part
  · exact (routine_extent _ _).trans (by change _ = 216; decide +kernel)
  · exact (routine_extent _ _).trans (by change _ = 1824; decide +kernel)

private theorem parser_code_loaded {base : Address} {entry : State} (c : Invocation base)
    (ctx : Context base c.cpu entry) (part : Crypto.BlsFpFromBytes.StandardARM64.Image) :
    (imageAt base (.fromBytes part)).CodeLoaded (parserView base entry).mem := by
  apply field_code_view (ctx.loaded (.fromBytes part))
  intro idx bounded
  rw [parser_code_base]
  have inside := caller_region_contains_offset _ (c.validCode (.fromBytes part)) idx
    (parser_code_extent base part ▸ bounded)
  cases part
  · exact .inl (.inl inside)
  · exact .inl (.inr (.inl inside))

private theorem parser_nested_separated {base : Address} (c : Invocation base) {entry : State}
    (geo : ParserGeometry c.cpu entry) :
    ∀ p, (parseScope (fromBytesAt base) (parserView base entry)).exclusive p →
      (parseScope (fromBytesAt base) (parserView base entry)).shared p → False := by
  rw [parser_view_scope]
  intro p exclusive shared
  change (parseStack entry).Contains p ∨ (parseOutput entry).Contains p at exclusive
  rw [geo.stack, geo.destination] at exclusive
  have frameMember : (frame c.cpu).Contains p :=
    exclusive.elim (local_inside c 960 176 (by decide)) (local_inside c 1136 48 (by decide))
  rcases shared with parser | multiply | modulus | radix | comparison | input
  · exact c.separated p (.inr frameMember) (.inr (.inl ⟨.fromBytes .parser, parser⟩))
  · exact c.separated p (.inr frameMember) (.inr (.inl ⟨.fromBytes .multiply, multiply⟩))
  · exact c.separated p (.inr frameMember) (.inr (.inr ⟨.parserModulus, modulus⟩))
  · exact c.separated p (.inr frameMember) (.inr (.inr ⟨.parserRadix, radix⟩))
  · exact c.separated p (.inr frameMember) (.inr (.inr ⟨.parserCompare, comparison⟩))
  · change (parseInput entry).Contains p at input
    rw [geo.source] at input
    exact exclusive.elim
      (fun h => local_disjoint c 960 176 1280 48 (by decide) (by decide) p ⟨h, input⟩)
      (fun h => local_disjoint c 1136 48 1280 48 (by decide) (by decide) p ⟨h, input⟩)

private theorem call_return_aligned {base : Address} (c : Invocation base) :
    (base + BitVec.ofNat 64 (CallSite.parse.offset + 4)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
  decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4400000 in
noncomputable def parserInvocationAt {base : Address} (c : Invocation base) (entry : State)
    (geo : ParserGeometry c.cpu entry) (ctx : Context base c.cpu entry)
    (running : entry.status = .Running) (entryPC : entry.pc = fromBytesAt base)
    (entrySP : entry.sp = workingStack c.cpu)
    (returnPC : entry.readReg64 .lr = base + BitVec.ofNat 64 (CallSite.parse.offset + 4)) :
    Parser (fromBytesAt base) := by
  let small := parserView base entry
  have atStack : small.sp = workingStack c.cpu := entrySP
  have sameInputs : parseInput small = rhsArea c.cpu := geo.source
  have sameOutputs : parseOutput small = xArea c.cpu := geo.destination
  have sameStack : parseStack small = parserFrame c.cpu := geo.stack
  have inputInside (p : Address) (held : (parseInput small).Contains p) : (frame c.cpu).Contains p := by
    rw [sameInputs] at held
    exact local_inside c 1280 48 (by decide) held
  have stackInside (p : Address) (held : (parseStack small).Contains p) : (frame c.cpu).Contains p := by
    rw [sameStack] at held
    exact local_inside c 960 176 (by decide) held
  have outputInside (p : Address) (held : (parseOutput small).Contains p) : (frame c.cpu).Contains p := by
    rw [sameOutputs] at held
    exact local_inside c 1136 48 (by decide) held
  have permissions := view_scoped (parseScope (fromBytesAt base) entry) entry.mem
  refine {
    cpu := small
    live := running
    pc := entryPC
    image := parser_code_loaded c ctx .parser
    multiplyImage := parser_code_loaded c ctx .multiply
    stackAligned := ?_
    savedAligned := ?_
    localAligned := ?_
    leafAligned := ?_
    returnAligned := ?_
    radixAligned := c.alignedLiteral .parserRadix
    inputAligned := sameInputs.symm ▸ rhs_aligned c
    parserAligned := c.alignedLiteral .parserCompare
    outputAligned := sameOutputs.symm ▸ x_aligned c
    constantAligned := c.alignedLiteral .parserModulus
    codeValid := c.validCode (.fromBytes .parser)
    stackValid := sameStack.symm ▸ local_valid c 960 176 (by decide)
    inputValid := sameInputs.symm ▸ local_valid c 1280 48 (by decide)
    radixValid := c.validLiteral .parserRadix
    outputValid := sameOutputs.symm ▸ local_valid c 1136 48 (by decide)
    multiplyValid := c.validCode (.fromBytes .multiply)
    parserValid := c.validLiteral .parserCompare
    constantsValid := c.validLiteral .parserModulus
    stackOutput := ?_
    separated := parser_nested_separated c geo
    readInput := ?_
    readRadix := ?_
    readConstants := ?_
    readParser := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    radixMatch := ?_
    parserMatch := ?_
    constantsMatch := ?_
    inverseMatch := ?_
    permissions := (parser_view_scope base entry).symm ▸ permissions }
  · as_aux_lemma =>
      change (small.sp &&& 15#64 == 0#64) = true
      rw [atStack, working_aligned c]
      rfl
  · exact (show (small.sp - 96#64) &&& 15#64 = 0#64 by
      rw [atStack, workingStack, BitVec.sub_sub]
      exact local_aligned c 400#64 (by decide))
  · as_aux_lemma =>
      change (small.sp - 144#64) &&& 15#64 = 0#64
      rw [atStack, workingStack, BitVec.sub_sub]
      exact local_aligned c 448#64 (by decide)
  · as_aux_lemma =>
      change (small.sp - 176#64) &&& 15#64 = 0#64
      rw [atStack, workingStack, BitVec.sub_sub]
      exact local_aligned c 480#64 (by decide)
  · as_aux_lemma =>
      change (entry.readReg64 .lr).toNat % 4 = 0
      rw [returnPC]
      exact call_return_aligned c
  · as_aux_lemma =>
      rw [sameStack, sameOutputs]
      exact local_disjoint c 960 176 1136 48 (by decide) (by decide)
  · as_aux_lemma =>
      intro p inside
      exact field_read_view (.inl (.inr (.inr (.inr (.inr (.inr inside))))))
        (ctx.read p (c.readFrame p (inputInside p inside)))
  · intro p inside
    exact field_read_view (.inl (.inr (.inr (.inr (.inl inside)))))
        (ctx.read p (c.readLiteral .parserRadix p inside))
  · intro p inside
    exact field_read_view (.inl (.inr (.inr (.inl inside))))
        (ctx.read p (c.readLiteral .parserModulus p inside))
  · intro p inside
    exact field_read_view (.inl (.inr (.inr (.inr (.inr (.inl inside))))))
      (ctx.read p (c.readLiteral .parserCompare p inside))
  · as_aux_lemma =>
      intro p inside
      exact field_read_view (.inr (.inl inside))
        (ctx.read p (c.readFrame p (stackInside p inside)))
  · as_aux_lemma =>
      intro p inside
      exact field_write_view (.inl inside)
        (ctx.write p (c.writeFrame p (stackInside p inside)))
  · as_aux_lemma =>
      intro p inside
      exact field_write_view (.inr inside)
        (ctx.write p (c.writeFrame p (outputInside p inside)))
  · as_aux_lemma =>
      change (readWords small.mem (literalArea base .parserRadix).base).value = _
      rw [show small.mem = _ from view_mem _ _, field_words_view,
        ctx.literal_words c .parserRadix (Nat.le_refl 48)]
      exact c.constants.radix
  · as_aux_lemma =>
      change readWords small.mem (literalArea base .parserCompare).base = _
      rw [show small.mem = _ from view_mem _ _, field_words_view,
        ctx.literal_words c .parserCompare (Nat.le_refl 48)]
      exact c.constants.directModulus .parserCompare (by simp)
  · as_aux_lemma =>
      change readWords small.mem (literalArea base .parserModulus).base = _
      rw [show small.mem = _ from view_mem _ _, field_words_view,
        ctx.literal_words c .parserModulus (by change 48 ≤ 56; decide)]
      exact c.constants.directModulus .parserModulus List.mem_cons_self
  · as_aux_lemma =>
      change small.mem.read64 ((literalArea base .parserModulus).base + 48#64) = _
      rw [show small.mem = _ from view_mem _ _, restricted_read64,
        ctx.literal_word c .parserModulus 48 (by change 56 ≤ 56; decide)]
      exact c.constants.mulInverse .parserModulus List.mem_cons_self

noncomputable def parserInvocation {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.parse.start) (ctx : Context base c.cpu (entered .parse s)) :
    Parser (fromBytesAt base) :=
  let dispatch := entered_effect .parse base s cur.pc
  parserInvocationAt c (entered .parse s) (parser_geometry cur.pc cur.stack) ctx
    (dispatch.live.trans cur.live) dispatch.pc (dispatch.stack.trans cur.stack) dispatch.link

end Crypto.BlsG1Uncompress.ARM64
