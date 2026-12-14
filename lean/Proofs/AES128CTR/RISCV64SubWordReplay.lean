import Proofs.AES128CTR.RISCV64SubWord
import Proofs.AES128CTR.RISCV64BitsliceReplay
import Proofs.AES128CTR.RISCV64SboxLeafReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)

theorem expand_at (base : BitVec 64) (off : Nat) :
    expandPC base off = CtrRoutine.expand.address base + BitVec.ofNat 64 off := by
  unfold expandPC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

def subWordBudget : Nat := 82 + 2 * bitsliceInstructions.length + 242 * sboxOperations.length

set_option maxRecDepth 8192 in
theorem subword_fragments_checked :
    checkFragment .expand 0x48 (expandRotateWord ++ clearSubWord ++ [storeSubWord]) = true ∧
      checkFragment .expand 0x7a [subWordArgument, subWordSboxCall] = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem subword_transpose_checked (inverse : Bool) :
    checkFragment .expand (subWordTransposeOffset inverse) (subWordArguments inverse ++ [subWordBitsliceCall inverse]) = true := by
  cases inverse <;> decide +kernel

structure SubWordPermissions (base : BitVec 64) (s : CPU) : Prop where
  stackRead : ∀ i : Fin 40, (Access.read (s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackWrite : ∀ i : Fin 40, (Access.write (s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  dataRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (subWordBuffer s) i) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (subWordBuffer s) i) .double).permitted s.mem = true
  direction : ∀ inverse, (Access.read (bitsliceDirectionAddress base inverse) .double).permitted s.mem = true

theorem SubWordPermissions.transport {base : BitVec 64} {s t : CPU} {events : List (List Access)}
    (perms : SubWordPermissions base s) (run : CtrNativeRun base s events t) (stack : t.reg 2#5 = s.reg 2#5) :
    SubWordPermissions base t := by
  have data : subWordBuffer t = subWordBuffer s := congrArg (· + 176#64) stack
  constructor <;> intro i
  · rw [stack]; exact run.permitted_after _ (perms.stackRead i)
  · rw [stack]; exact run.permitted_after _ (perms.stackWrite i)
  · rw [data]; exact run.permitted_after _ (perms.dataRead i)
  · rw [data]; exact run.permitted_after _ (perms.dataWrite i)
  · exact run.permitted_after _ (perms.direction i)

private theorem transpose_entry_code (s : CPU) (inverse : Bool) :
    runDecoded (subWordArguments inverse ++ [subWordBitsliceCall inverse]) s = subWordTransposeEntry s inverse := by
  rw [run_append]
  cases inverse <;> rfl

private theorem sbox_entry_code (s : CPU) : runDecoded [subWordArgument, subWordSboxCall] s = subWordSboxEntry s := rfl

private def subwordTransposeEvents (s : CPU) (inverse : Bool) : List (List Access) :=
  observations (subWordArguments inverse ++ [subWordBitsliceCall inverse]) s ++ bitsliceEvents (subWordTransposeEntry s inverse)

private def subwordSboxEvents (s : CPU) : List (List Access) :=
  observations [subWordArgument, subWordSboxCall] s ++ sboxEvents (subWordSboxEntry s)

def subWordEvents (s : CPU) : List (List Access) :=
  (subwordTransposeEvents s false ++ subwordSboxEvents (subWordForward s)) ++ subwordTransposeEvents (subWordMiddle s) true

attribute [local irreducible] runDecoded executeBitslice executeSbox

set_option maxRecDepth 8192 in
private theorem subword_transpose_native (base : BitVec 64) (s : CPU) (inverse : Bool)
    (pc : s.pc = expandPC base (subWordTransposeOffset inverse)) (perms : SubWordPermissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (subwordTransposeEvents s inverse) (subWordTranspose s inverse) ∧
      (subwordTransposeEvents s inverse).length ≤ 4 + bitsliceInstructions.length := by
  let opened := subWordTransposeEntry s inverse
  have called := fragment_observed (subword_transpose_checked inverse)
    (pc.trans (expand_at base _)) code entry (DataGrants.no_memory _ _ (by cases inverse <;> decide +kernel))
  rw [transpose_entry_code] at called
  obtain ⟨effect, direction, _, cursor⟩ := subword_transpose_entry base s inverse pc
  have stack (i : Fin 2) : leafStack opened + BitVec.ofNat 64 (8 * i.val) =
      s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * (38 + i.val)) := by
    rw [leafStack, effect.sp, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have rights : BitslicePermissions opened := by
    constructor
    · intro i; rw [stack]; exact called.permitted_after _ (perms.stackRead ⟨38 + i.val, by have := i.isLt; omega⟩)
    · intro i; rw [stack]; exact called.permitted_after _ (perms.stackWrite ⟨38 + i.val, by have := i.isLt; omega⟩)
    · intro i; rw [laneAddress, effect.data]; exact called.permitted_after _ (perms.dataRead i)
    · rw [direction]; exact called.permitted_after _ (perms.direction inverse)
    · intro i; rw [laneAddress, effect.data]; exact called.permitted_after _ (perms.dataWrite i)
  obtain ⟨transposed, tailSize⟩ := bitslice_native_observed base opened cursor rights (called.keeps_code code) (called.keeps_exec entry)
  have args : (subWordArguments inverse ++ [subWordBitsliceCall inverse]).length = 4 := by cases inverse <;> rfl
  refine ⟨called.append transposed, ?_⟩
  simp only [subwordTransposeEvents, List.length_append, observations_length, args]
  change 4 + (bitsliceEvents opened).length ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem subword_sbox_native (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x7a)
    (perms : SubWordPermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (subwordSboxEvents s) (subWordSubstitute s) ∧
      (subwordSboxEvents s).length ≤ 74 + 242 * sboxOperations.length := by
  let opened := subWordSboxEntry s
  have called := fragment_observed subword_fragments_checked.2 (pc.trans (expand_at base _))
    code entry (DataGrants.no_memory _ _ (by decide +kernel))
  rw [sbox_entry_code] at called
  obtain ⟨effect, _, cursor⟩ := subword_sbox_entry base s pc
  have rights : SboxPermissions opened := by
    constructor <;> intro i
    · rw [sboxStack, effect.sp]; exact called.permitted_after _ (perms.stackRead i)
    · rw [sboxStack, effect.sp]; exact called.permitted_after _ (perms.stackWrite i)
    · rw [laneAddress, effect.data]; exact called.permitted_after _ (perms.dataRead i)
    · rw [laneAddress, effect.data]; exact called.permitted_after _ (perms.dataWrite i)
  obtain ⟨substituted, tailSize⟩ := sbox_leaf_native_observed base opened cursor rights (called.keeps_code code) (called.keeps_exec entry)
  refine ⟨called.append substituted, ?_⟩
  simp only [subwordSboxEvents, List.length_append, observations_length, List.length_cons, List.length_nil]
  change 2 + (sboxEvents opened).length ≤ _
  omega

attribute [local irreducible] subWordTranspose subWordSubstitute

set_option maxRecDepth 8192 in
theorem subword_observed (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x6c) (aligned : base.toNat % 2 = 0)
    (access : SubWordAccess s) (perms : SubWordPermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (subWordEvents s) (executeSubWord s) ∧ (subWordEvents s).length ≤ subWordBudget := by
  let forward := subWordForward s
  let middle := subWordMiddle s
  obtain ⟨transposed, headSize⟩ := subword_transpose_native base s false pc perms code entry
  have first := subword_transpose_effect base s false pc aligned access.forward
  have forwardPerms : SubWordPermissions base forward := perms.transport transposed first.sp
  obtain ⟨substituted, midSize⟩ := subword_sbox_native base forward first.cursor forwardPerms
    (transposed.keeps_code code) (transposed.keeps_exec entry)
  have second := subword_sbox_effect base forward first.cursor aligned access.middle
  have forwardRun : CtrNativeRun base s (subwordTransposeEvents s false) forward := transposed
  have through : CtrNativeRun base s (subwordTransposeEvents s false ++ subwordSboxEvents forward) middle := forwardRun.append substituted
  have middlePerms : SubWordPermissions base middle := perms.transport through (second.sp.trans first.sp)
  obtain ⟨inverted, tailSize⟩ := subword_transpose_native base middle true second.cursor middlePerms
    (through.keeps_code code) (through.keeps_exec entry)
  refine ⟨through.append inverted, ?_⟩
  simp only [subWordEvents, subWordBudget, List.length_append]
  change (subwordTransposeEvents s false).length + (subwordSboxEvents forward).length + (subwordTransposeEvents middle true).length ≤ _
  omega

theorem subword_native (base : BitVec 64) (s : CPU) (pc : s.pc = expandPC base 0x6c) (aligned : base.toNat % 2 = 0)
    (access : SubWordAccess s) (perms : SubWordPermissions base s) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeSubWord s) ∧ events.length ≤ subWordBudget :=
  ⟨_, subword_observed base s pc aligned access perms code entry⟩

def expansionPublicRegisters : List Reg := [0#5, 2#5, 9#5, 18#5, 19#5, 20#5]

private theorem subword_result_public {s t outS outT : CPU} {wordsS wordsT : Words} {size : Nat} {next : BitVec 64}
    (same : PublicFlow expansionPublicRegisters s t)
    (a : SubWordResult s outS wordsS size next) (b : SubWordResult t outT wordsT size next) :
    PublicFlow expansionPublicRegisters outS outT := by
  refine ⟨a.cursor.trans b.cursor.symm, ?_⟩
  intro r member
  rcases (show r = 0#5 ∨ r = 2#5 ∨ expansionKeeps r by simpa [expansionPublicRegisters, expansionKeeps] using member)
    with h | h | h
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · subst r
    rw [a.sp, b.sp]
    exact same.regs _ member
  · rw [a.keeps r h, b.keeps r h]
    exact same.regs r member

set_option maxRecDepth 8192 in
private theorem transpose_public (base : BitVec 64) (inverse : Bool) {s t : CPU} (same : PublicFlow expansionPublicRegisters s t)
    (pc : s.pc = expandPC base (subWordTransposeOffset inverse)) (aligned : base.toNat % 2 = 0)
    (a : SubWordTransposeAccess s inverse) (b : SubWordTransposeAccess t inverse) :
    subwordTransposeEvents s inverse = subwordTransposeEvents t inverse ∧
      PublicFlow expansionPublicRegisters (subWordTranspose s inverse) (subWordTranspose t inverse) := by
  have pcT := same.pc.symm.trans pc
  have args := public_fragment (ops := subWordArguments inverse ++ [subWordBitsliceCall inverse])
    (selected := []) (by cases inverse <;> decide +kernel) same
  obtain ⟨aCall, aMode, aLink, aPC⟩ := subword_transpose_entry base s inverse pc
  obtain ⟨bCall, bMode, bLink, bPC⟩ := subword_transpose_entry base t inverse pcT
  have sp := same.regs 2#5 (by simp [expansionPublicRegisters])
  have started : PublicFlow bitslicePublicRegs (subWordTransposeEntry s inverse) (subWordTransposeEntry t inverse) := by
    refine ⟨aPC.trans bPC.symm, ?_⟩
    intro r member
    simp only [bitslicePublicRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [aLink, bLink]
    · rw [aCall.sp, bCall.sp, sp]
    · rw [aCall.data, bCall.data, subWordBuffer, subWordBuffer, sp]
    · rw [aMode, bMode]
  exact ⟨congrArg₂ List.append args.1 (bitslice_public_trace started (by
    dsimp only
    rw [bitslice_entered_direction _ a.apart, bitslice_entered_direction _ b.apart]
    exact a.direction.trans b.direction.symm)),
    subword_result_public same (subword_transpose_effect base s inverse pc aligned a)
      (subword_transpose_effect base t inverse pcT aligned b)⟩

set_option maxRecDepth 8192 in
private theorem substitute_public (base : BitVec 64) {s t : CPU} (same : PublicFlow expansionPublicRegisters s t)
    (pc : s.pc = expandPC base 0x7a) (aligned : base.toNat % 2 = 0)
    (a : SboxLeafSeparation (subWordSboxEntry s)) (b : SboxLeafSeparation (subWordSboxEntry t)) :
    subwordSboxEvents s = subwordSboxEvents t ∧ PublicFlow expansionPublicRegisters (subWordSubstitute s) (subWordSubstitute t) := by
  have pcT := same.pc.symm.trans pc
  have args := public_fragment (ops := [subWordArgument, subWordSboxCall]) (selected := []) (by decide +kernel) same
  obtain ⟨aCall, aLink, aPC⟩ := subword_sbox_entry base s pc
  obtain ⟨bCall, bLink, bPC⟩ := subword_sbox_entry base t pcT
  have sp := same.regs 2#5 (by simp [expansionPublicRegisters])
  have started : PublicFlow sboxPublicRegisters (subWordSboxEntry s) (subWordSboxEntry t) := by
    refine ⟨aPC.trans bPC.symm, ?_⟩
    intro r member
    simp only [sboxPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · rw [aLink, bLink]
    · rw [aCall.sp, bCall.sp, sp]
    · rw [aCall.data, bCall.data, subWordBuffer, subWordBuffer, sp]
  exact ⟨congrArg₂ List.append args.1 (sbox_leaf_public_trace started),
    subword_result_public same (subword_sbox_effect base s pc aligned a)
      (subword_sbox_effect base t pcT aligned b)⟩

set_option maxRecDepth 8192 in
theorem subword_public_trace (base : BitVec 64) {s t : CPU} (same : PublicFlow expansionPublicRegisters s t)
    (pc : s.pc = expandPC base 0x6c) (aligned : base.toNat % 2 = 0) (a : SubWordAccess s) (b : SubWordAccess t) :
    subWordEvents s = subWordEvents t ∧ PublicFlow expansionPublicRegisters (executeSubWord s) (executeSubWord t) := by
  have forward := transpose_public base false same pc aligned a.forward b.forward
  have next := subword_transpose_effect base s false pc aligned a.forward
  have substituted := substitute_public base forward.2 next.cursor aligned a.middle b.middle
  have cursor := (subword_sbox_effect base (subWordForward s) next.cursor aligned a.middle).cursor
  have inverse := transpose_public base true substituted.2 cursor aligned a.inverse b.inverse
  exact ⟨congrArg₂ List.append (congrArg₂ List.append forward.1 substituted.1) inverse.1, inverse.2⟩

end Crypto.AES128CTR.RISCV64
