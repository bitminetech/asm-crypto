import Proofs.KzgChallenge.RISCVPrepare
import Proofs.KzgChallenge.RISCVHashEntry

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op Replay CodeGrants loaded execute checkFragment fragment_replay)

def callOffset (hash : Bool) : Nat := if hash then 164 else 182

def relativeTarget (image : Image) (hash : Bool) : Int :=
  if hash then image.linked.shaOffset else image.linked.digestOffset

def callOp (image : Image) (hash : Bool) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofInt 64 (relativeTarget image hash - callOffset hash))))

def callTarget (image : Image) (base : Addr) (hash : Bool) : Addr :=
  base + BitVec.ofInt 64 (relativeTarget image hash)

def called (image : Image) (base : Addr) (hash : Bool) (s : CPU) : CPU :=
  {s.put 1#5 (base + BitVec.ofNat 64 (callOffset hash + 4)) with pc := callTarget image base hash}

theorem call_site (image : Image) (hash : Bool) :
    checkFragment image.chunks (callOffset hash) [callOp image hash] = true := by
  cases image <;> cases hash <;> decide +kernel

theorem call_effect (image : Image) (base : Addr) (hash : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (callOffset hash)) :
    (callOp image hash).step s = called image base hash s := by
  have jump : s.pc + BitVec.ofInt 64 (relativeTarget image hash - callOffset hash) =
      callTarget image base hash := by
    rw [pc, BitVec.add_assoc]
    cases image <;> cases hash <;> rfl
  have link : s.pc + 4#64 = base + BitVec.ofNat 64 (callOffset hash + 4) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  cases s
  simp only [callOp, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    called, Crypto.RISCV64.CPU.put]
  rw [link, jump]

theorem edge_path (image : Image) (base : Addr) (hash : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (callOffset hash)) (code : loaded image.chunks base s)
    (rights : CodeGrants image.chunks base s) :
    Replay image.chunks base s [callOp image hash] [[.fetch s.pc 4]] (called image base hash s) := by
  obtain ⟨trace, ran⟩ := fragment_replay (call_site image hash) pc code rights ⟨rfl, trivial⟩
  change Replay image.chunks base s [callOp image hash] trace ((callOp image hash).step s) at ran
  have shape : trace = [[.fetch s.pc 4]] := by
    cases ran with
    | step fetched granted rest =>
      cases rest
      rfl
  rwa [shape, call_effect _ _ _ _ pc] at ran

end Crypto.Kzg.Challenge.RISCV64
