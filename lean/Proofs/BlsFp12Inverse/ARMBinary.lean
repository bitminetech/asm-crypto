import Proofs.BlsFp12Inverse.ARMMultiply
import Proofs.BlsFp12Mul.ARMBinary
import Proofs.BlsFp12Inverse.Values

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp6Mul.ARM64 (packed_words words_injective)
open Crypto.BlsFp12Mul.ARM64 (lane lane_canonical read_collect)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Inverse.ARM64 (childBase)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

def pool (base : Address) : Region := slice (constants base) 0 48

theorem pool_valid {base : Address} (c : Invocation base) : (pool base).Valid :=
  slice_valid _ 0 48 c.validConstants (by decide : 48 ≤ 56) (by decide)

theorem pool_inside {base : Address} (c : Invocation base) (p : Address) (h : (pool base).Contains p) :
    constantMember base p :=
  .inr (.inl (slice_inside _ 0 48 c.validConstants (by decide : 48 ≤ 56) (by decide) p h))

theorem pool_separate {base : Address} (c : Invocation base) (d : Destination) :
    ((layout c.cpu).field d.group d.index).Disjoint (pool base) :=
  fun p h => c.noConstantWrite p (writable c d p h.1) (pool_inside c p h.2)

theorem pool_value {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s) :
    readWords s.mem (pool base).base = modulusWords := by
  change readWords s.mem ((constants base).base + 0#64) = _
  rw [BitVec.add_zero]
  apply words_injective
  rw [← packed_words, (child_constants c ctx).1, BlsFpNeg.modulusWords_value]

theorem pool_read {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s) :
    Reads s.mem (pool base).base := by
  intro j
  exact caller_region_read _ _ (pool_valid c)
    (fun p h => ctx.read p (c.readConstants p (pool_inside c p h))) _ _
    (by change _ ≤ 48; have := j.isLt; omega)

theorem lane_read {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (a : Operand) (i : Fin 6) : Reads s.mem (lane ((layout c.cpu).address a.group a.index) i) := by
  intro j
  unfold lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ (field_valid (valid_layout c) a.group a.index) (read_operand c ctx a) _ _
    (by change _ ≤ 288; have := i.isLt; have := j.isLt; omega)

theorem lane_write {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (d : Destination) (i : Fin 6) : Writes s.mem (lane ((layout c.cpu).address d.group d.index) i) := by
  intro j
  unfold lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_write _ _ (field_valid (valid_layout c) d.group d.index) (write_destination c ctx d) _ _
    (by change _ ≤ 288; have := i.isLt; have := j.isLt; omega)

theorem registers {s t : State} (kept : RegisterFrame nativeSaved s t) :
    RegisterFrame BlsFp6Mul.ARM64.keepPlatform s t := by
  refine ⟨?_, kept.vectors, kept.fpsr, kept.threadPointer⟩
  intro r selected
  have range : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true selected
  exact kept.regs r (by unfold nativeSaved; exact decide_eq_true ⟨range.1, by omega⟩)

end Crypto.BlsFp12Inverse.ARM64
