import Proofs.Ed25519PublicKey.X86PowerReference
import Proofs.Ed25519PublicKey.X86PowerBoundaryTrace
import Proofs.Ed25519PublicKey.X86CallerPointLink
import Proofs.Ed25519PublicKey.X86CallerPointSnapshotReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open EthLib.Base.ByteOrder (ofLE)
open Crypto.X25519.Add (Words)

private def initialPowerWord (i : Nat) : Val := if i = 0 then 1#64 else 0#64

private def initialPowerStore (i : Nat) : Instr :=
  storeImmediate .rsp (BitVec.ofNat 64 (32 + 8 * i)) (initialPowerWord i) 9

private def powerInitCount : Instr := ⟨.mov .d (.reg .r12) (.imm 254#64), 6⟩

private def initialPowerPrefix (s : Cpu) (n : Nat) := run ((List.range n).map initialPowerStore) s

private theorem initialPowerPrefix_effect (s : Cpu) (n : Nat) (live : s.ms = none) :
    let out := initialPowerPrefix s n
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp + 32#64) initialPowerWord n ∧
      out.regs = s.regs ∧ out.ms = none := by
  induction n with
  | zero => exact ⟨rfl, rfl, live⟩
  | succ n ih =>
    let mid := initialPowerPrefix s n
    have shape : initialPowerPrefix s (n + 1) = step (initialPowerStore n) mid := by
      simp only [initialPowerPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil, run,
        List.foldl_append, List.foldl_cons, List.foldl_nil, mid]
    rw [shape]
    rw [show step (initialPowerStore n) mid = _ from store_immediate_effect _ _ _ _ _ ih.2.2]
    refine ⟨?_, ih.2.1, ih.2.2⟩
    rw [byteView_write64, ih.1, ih.2.1]
    have address : s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * n) =
        s.regs.get .rsp + 32#64 + BitVec.ofNat 64 (8 * n) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [address]
    rfl

set_option maxRecDepth 8192 in
theorem powerInit_memory (s : Cpu) (live : s.ms = none) :
    let out := run powerInit s
    byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rsp + 32#64) initialPowerWord 4 ∧
      (∀ r : GPR, r ≠ .r12 → out.regs.get r = s.regs.get r) := by
  let before := initialPowerPrefix s 4
  have m := initialPowerPrefix_effect s 4 live
  change byteView (step powerInitCount before).mem =
    writeWords (byteView s.mem) (s.regs.get .rsp + 32#64) initialPowerWord 4 ∧
    (∀ r : GPR, r ≠ .r12 → (step powerInitCount before).regs.get r = s.regs.get r)
  unfold powerInitCount
  rw [step_mov_reg_imm _ _ _ m.2.2]
  exact ⟨m.1, fun r keep => (Regs.get_set_ne _ _ _ _ (Ne.symm keep)).trans (congrArg (·.get r) m.2.1)⟩

set_option maxRecDepth 8192 in
theorem powerInit_value (s : Cpu) (live : s.ms = none) : ofLE (powerAccumulator (run powerInit s)) = 1 := by
  let out := run powerInit s
  let p := s.regs.get .rsp + 32#64
  have memory := powerInit_memory s live
  have word (i : Fin 4) : out.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = initialPowerWord i.val := by
    rw [byteView_read64, show byteView out.mem = _ from memory.1]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have w0 : out.mem.readSize .q p = 1#64 := by
    have a := word ⟨0, by decide⟩
    change out.mem.readSize .q (p + 0#64) = 1#64 at a
    rwa [BitVec.add_zero] at a
  have w1 : out.mem.readSize .q (p + 8#64) = 0#64 := word ⟨1, by decide⟩
  have w2 : out.mem.readSize .q (p + 16#64) = 0#64 := word ⟨2, by decide⟩
  have w3 : out.mem.readSize .q (p + 24#64) = 0#64 := word ⟨3, by decide⟩
  have value : powerAccumulator out = (⟨1#64, 0#64, 0#64, 0#64⟩ : Words).bytes := by
    rw [powerAccumulator, show out.regs.get .rsp = _ from memory.2 .rsp (by decide)]
    change (⟨out.mem.readSize .q p, out.mem.readSize .q (p + 8#64),
      out.mem.readSize .q (p + 16#64), out.mem.readSize .q (p + 24#64)⟩ : Words).bytes = _
    rw [w0, w1, w2, w3]
  rw [value]
  decide +kernel

theorem powerInit_keepsInput (s : Cpu) (live : s.ms = none) :
    fieldAt (run powerInit s) (s.regs.get .rsp) = fieldAt s (s.regs.get .rsp) := by
  apply fieldAt_agrees
  intro j
  have top := powerInit_memory s live
  rw [top.1]
  exact writeWords_outside _ _ _ 4 _ (slotGap _ j.val 32 (by have := j.isLt; omega) (by decide) 32 (by decide) (Or.inl j.isLt))

end Crypto.Ed25519.PublicKey.X86_64
