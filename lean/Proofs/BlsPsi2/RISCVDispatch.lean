import Proofs.BlsPsi2.RISCVArguments
import Proofs.BlsPsi2.RISCVSail
import Proofs.BlsPsi2.RISCVScanMany
import Proofs.BlsG2Affine.RISCVNative
import Proofs.BlsFp2MulFpStandard.RISCVSchedule
import Proofs.BlsFp2NegStandard.RISCVReplay

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants)
open Crypto.P256.ModAdd.RISCV64 (sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants scalar callerLeave)
open Crypto.Keccak256 (byteLength)

inductive Child where
  | affine | scale | negate

def Child.site : Child → Nat
  | .affine => 66
  | .scale => 84
  | .negate => 124

def Child.delta : Child → Int
  | .affine => riscvAffineDelta
  | .scale => riscvMulDelta
  | .negate => riscvNegDelta

def Child.base (c : Child) (base : Addr) : Addr := base + BitVec.ofInt 64 c.delta

def Child.call (c : Child) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (c.delta - Int.ofNat c.site)))))

set_option maxRecDepth 14000 in
theorem child_decodes (c : Child) : checkFragment riscvInstructions c.site [c.call] = true := by
  cases c <;> decide +kernel

def withCode (s : CPU) (base : Addr) : CPU := {s with pc := base}

inductive Image where
  | wrapper
  | affine (i : Crypto.BlsG2Affine.RISCV64.Image)
  | scale (i : Crypto.BlsFp2MulFpStandard.RISCV64.ImageId)
  | negate (i : Crypto.BlsFp2NegStandard.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .affine i => i.bytes
  | .scale i => i.bytes
  | .negate i => i.bytes

def Image.address (i : Image) (s : CPU) (base : Addr) : Addr :=
  match i with
  | .wrapper => base
  | .affine i => i.address (withCode s (Child.affine.base base))
  | .scale i => i.addr (withCode s (Child.scale.base base))
  | .negate i => i.addr (withCode s (Child.negate.base base))

def Image.extent (i : Image) (s : CPU) (base : Addr) : Region :=
  ⟨i.address s base,byteLength i.bytes+2⟩

structure Mapped (base : Addr) (origin now : CPU) : Prop where
  loaded : ∀ i : Image, Loaded i.bytes (i.address origin base) now.mem
  grants : ∀ i : Image, CodeGrants i.bytes (i.address origin base) now
  sail : ∀ i : Image, ChunkCodePlacement i.bytes (i.address origin base) now.mem

def leave : List Op := (callerLeave 192).map Op.core
theorem leave_code : checkFragment riscvInstructions 204 leave = true := by decide +kernel

private theorem call_delta (c : Child) (base : Addr) :
    base+BitVec.ofNat 64 c.site+BitVec.ofInt 64 (c.delta-Int.ofNat c.site) = c.base base := by
  cases c <;> rw [BitVec.add_assoc] <;> rfl

structure ChildEntry (c : Child) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = c.base base
  ret : t.reg 1 = base+BitVec.ofNat 64 (c.site+4)
  mem : t.mem = s.mem
  reg : ∀ r : Reg, r ≠ 1 → t.reg r = s.reg r

theorem child_entry {base : Addr} {s : CPU} (c : Child)
    (pc : s.pc = base+BitVec.ofNat 64 c.site) : ChildEntry c base s (c.call.step s) := by
  have effect : c.call.step s =
    {(s.put 1#5 (s.pc+4#64)) with pc := s.pc+BitVec.ofInt 64 (c.delta-Int.ofNat c.site)} := rfl
  rw [effect]
  refine ⟨?_,?_,rfl,?_⟩
  · change s.pc+BitVec.ofInt 64 (c.delta-Int.ofNat c.site) = _
    rw [pc]
    exact call_delta c base
  · change (s.put 1#5 (s.pc+4#64)).reg 1#5 = _
    simp (config := {decide := true}) only [reg_put,if_neg,if_pos,pc,BitVec.ofNat_add,BitVec.add_assoc]
  · intro r h
    change (s.put 1#5 (s.pc+4#64)).reg r = _
    by_cases zero : r = 0
    · subst r; simp only [Crypto.RISCV64.reg_zero]
    · change r ≠ 1#5 at h
      rw [reg_put,if_neg zero,if_neg h]

end Crypto.BlsPsi2.RISCV64
