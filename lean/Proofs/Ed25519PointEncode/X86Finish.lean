import Proofs.Ed25519PointEncode.X86SignStore
import Proofs.Ed25519PointEncode.X86FieldAreas

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def copyWordCode (i : Nat) : List Instr :=
  [loadLocal .rdx (32 + 8 * i), storeOutput .rdx (8 * i)]

def copyOnly (s : Cpu) (i : Nat) := run (copyWordCode i) s
def encodedPointStored (s : Cpu) := run encodeFinishCode s

def copyValue (s : Cpu) (i : Nat) : Val :=
  s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i))

structure CopyWordView (s out : Cpu) (i : Nat) : Prop where
  memory : out.mem = s.mem.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 (8 * i)) (copyValue s i)
  stack : out.regs.get .rsp = s.regs.get .rsp
  target : out.regs.get .rbx = s.regs.get .rbx
  status : out.regs.get .rax = s.regs.get .rax
  pc : out.rip = s.rip + 5#64 + BitVec.ofNat 64 (if 8 * i = 0 then 3 else 4)
  live : out.ms = none

theorem copyEffect (s : Cpu) (i : Nat) (live : s.ms = none) :
    CopyWordView s (copyOnly s i) i := by
  change CopyWordView s (step (storeOutput .rdx (8 * i)) (step (loadLocal .rdx (32 + 8 * i)) s)) i
  rw [loadLocalEffect _ _ _ live, storeOutputEffect _ _ _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, copyValue, live]

private theorem finishCodeShape :
    encodeFinishCode = ((signCode ++ copyWordCode 0) ++ copyWordCode 1) ++ copyWordCode 2 := by
  rfl

theorem finish_shape (s : Cpu) :
    encodedPointStored s = copyOnly (copyOnly (copyOnly (signStored s) 0) 1) 2 := by
  unfold encodedPointStored copyOnly signStored
  rw [finishCodeShape]
  simp only [run, List.foldl_append]

attribute [local irreducible] encodedPointStored copyOnly signStored

theorem finishState (s : Cpu) (live : s.ms = none) :
    let out := encodedPointStored s
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbx = s.regs.get .rbx ∧
      out.regs.get .rax = s.regs.get .rax ∧ out.rip = s.rip + 46#64 ∧ out.ms = none := by
  rw [finish_shape]
  let signed := signStored s
  let first := copyOnly signed 0
  let second := copyOnly first 1
  have sign := signStoredEffect s live
  have a := copyEffect signed 0 sign.live
  have b := copyEffect first 1 a.live
  have c := copyEffect second 2 b.live
  refine ⟨c.stack.trans (b.stack.trans (a.stack.trans sign.stack)),
    c.target.trans (b.target.trans (a.target.trans sign.target)),
    c.status.trans (b.status.trans (a.status.trans sign.status)), ?_, c.live⟩
  rw [c.pc, b.pc, a.pc, sign.pc]
  simp only [Nat.mul_zero, Nat.reduceMul, Nat.reduceEqDiff, if_false, BitVec.add_assoc]
  rfl

private theorem wordCopyUnchanged (s : Cpu) (a p v : Val)
    (apart : ∀ j : Fin 8, 8 ≤ (p + BitVec.ofNat 64 j.val - a).toNat) :
    (s.mem.writeSize .q a v).readSize .q p = s.mem.readSize .q p := by
  rw [byteView_read64, byteView_read64, byteView_write64]
  apply read64_eq_of_cells
  intro j
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (apart j)

structure EncodeFinishAccess (s : Cpu) : Prop where
  live : s.ms = none
  separate : ∀ (i : Fin 3) (dst : Fin 4) (j : Fin 8),
    8 ≤ (s.regs.get .rsp + BitVec.ofNat 64 (32 + 8 * i.val) + BitVec.ofNat 64 j.val -
      (s.regs.get .rbx + BitVec.ofNat 64 (8 * dst.val))).toNat

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem finishMemory (s : Cpu) (access : EncodeFinishAccess s) :
    let p := s.regs.get .rbx
    let w := (setSignBit (encodeXLimb s) (encodeYLimb s)).high
    byteView (encodedPointStored s).mem =
      writeWords (byteView (s.mem.writeSize .q (p + 24#64) w)) p (copyValue s) 3 := by
  rw [finish_shape]
  let signed := signStored s
  let first := copyOnly signed 0
  let second := copyOnly first 1
  have sign := signStoredEffect s access.live
  have a := copyEffect signed 0 sign.live
  have b := copyEffect first 1 a.live
  have c := copyEffect second 2 b.live
  have keptSign (i : Fin 3) : copyValue signed i.val = copyValue s i.val := by
    unfold copyValue
    rw [sign.stack, sign.memory]
    exact wordCopyUnchanged _ _ _ _ (access.separate i ⟨3, by decide⟩)
  have keptFirst (i : Fin 3) : copyValue first i.val = copyValue s i.val := by
    calc
      copyValue first i.val = copyValue signed i.val := by
        unfold copyValue
        rw [a.stack, a.memory]
        apply wordCopyUnchanged
        intro j
        rw [sign.stack, sign.target]
        exact access.separate i ⟨0, by decide⟩ j
      _ = _ := keptSign i
  have keptSecond (i : Fin 3) : copyValue second i.val = copyValue s i.val := by
    calc
      copyValue second i.val = copyValue first i.val := by
        unfold copyValue
        rw [b.stack, b.memory]
        apply wordCopyUnchanged
        intro j
        rw [a.stack, a.target, sign.stack, sign.target]
        exact access.separate i ⟨1, by decide⟩ j
      _ = _ := keptFirst i
  rw [c.memory, b.target, a.target, sign.target,
    show copyValue second 2 = copyValue s 2 from keptSecond ⟨2, by decide⟩,
    b.memory, a.target, sign.target,
    show copyValue first 1 = copyValue s 1 from keptFirst ⟨1, by decide⟩,
    a.memory, sign.target, show copyValue signed 0 = copyValue s 0 from keptSign ⟨0, by decide⟩,
    sign.memory]
  simp only [byteView_write64, writeWords]

end Crypto.Ed25519.PointEncode.X86_64
