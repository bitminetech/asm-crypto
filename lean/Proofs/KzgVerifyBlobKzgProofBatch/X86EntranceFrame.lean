import Proofs.KzgVerifyBlobKzgProofBatch.X86EntrancePath

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


structure Snapshot where
  stack : BitVec 64
  cfg : BitVec 64
  blobs : BitVec 64
  keys : BitVec 64
  proofs : BitVec 64
  scratch : BitVec 64
  out : BitVec 64
  n : BitVec 64

def snapshot (s : Cpu) : Snapshot :=
  ⟨s.regs.get .rsp,
    s.regs.get .rbx,
    s.regs.get .rsi,
    s.regs.get .rdx,
    s.regs.get .rcx,
    s.regs.get .r14,
    s.regs.get .r15,
    s.regs.get .r13⟩

variable {ctx : Context} {v : Input} {proof : Bool} {s : Cpu}

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.BatchImages.X86_64 (sized sized_effect compareSize)

private theorem compare_effect (s : Cpu) (r : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.mem (fromReg r 0)) (.reg .rax), len⟩ s =
      {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.get r)) (s.regs.get .rax) s.flags,
              rip := s.rip + BitVec.ofNat 64 len} := by
  simp [fromReg, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q, Cpu.setFlags, Cpu.setRip, Cpu.readMem]


theorem Capacity.frame (h : Capacity ctx v s) : snapshot (cpu .capacity s) = snapshot s := by
  obtain ⟨regs,pos,_,live⟩ := sized_effect s true h.live
  change snapshot (step (Crypto.Kzg.BatchImages.X86_64.branch true) (step (compareSize true) (sized s true))) = _
  dsimp only [Crypto.Kzg.BatchImages.X86_64.branch,compareSize]
  rw [compare_effect _ _ _ live, step_jcc _ _ (by exact live) (fun _ => by
    rw [pos];simp [BitVec.add_assoc];exact h.target)]
  simp (config := {decide := true}) [snapshot,regs,Regs.get_set_ne]

theorem Length.frame (h : Length ctx v proof s) : snapshot (cpu (part proof) s) = snapshot s := by
  have eq : block (part proof) = Crypto.Kzg.BatchImages.X86_64.Lengths.ops (field proof) := by cases proof <;> rfl
  unfold cpu
  rw [eq,Crypto.Kzg.BatchImages.X86_64.Lengths.effect s (field proof) h.live h.target]
  rfl

#print axioms Capacity.frame
#print axioms Length.frame
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
