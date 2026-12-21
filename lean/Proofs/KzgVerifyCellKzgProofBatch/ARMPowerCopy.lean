import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerSelect

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.Kzg.FrInverse.ARM64 (copyAt copiedAt copy_literal)
open Crypto.Poly1305.ARM64 (run_append)

def initial (s : State) := runDecoded selectOps s
def seeded (s : State) := runDecoded (code .seed) s

structure Seed (c : Context) (l : Layout) (v : Input) (k : Stack) (s : State) : Prop where
  pc : s.pc = c.base + 696#64
  image : Installed c s
  room : Table.Room l v k
  pos : 0 < v.commitments.size
  dest : s.mem.read64 (s.sp + 40#64) = (cell l v 0).base
  pool : Literal s.mem (literal c.base) (l.scratch v)
  live : s.status = .Running
  align : s.spAligned = true
  grant : s.mem.canRead (s.sp + 40#64) 8 = true
  reads : ReadBlock s.mem (literal c.base)
  writes : WriteBlock s.mem (cell l v 0).base

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : State} {x : Fr}

theorem Seed.effect (h : Seed c l v k s) :
    Arrays.Keep s (seeded s) ∧ (seeded s).pc = c.base + 732#64 ∧
    (seeded s).readReg64 .x27 = (cell l v 0).base ∧ (seeded s).readReg64 .x28 = 1#64 ∧
    BatchInverse.Stored (cell l v 0) s.mem (seeded s).mem
      (BatchInverse.residue s.mem (literal c.base)) := by
  obtain ⟨a,b,d,pc,mem,keep⟩ := selected s _ h.pc h.align h.grant
  rw [h.dest] at b d
  have ok := (location h.room h.pos).1
  obtain ⟨path,ram⟩ := copy_literal (initial s)
    (by unfold initial; rw [a]; exact h.pool.valid) (by unfold initial; rw [b]; exact ok)
    (by unfold initial; rw [a,b]; exact free h.room h.pos h.pool)
    (by unfold initial; rw [mem,a]; exact h.reads) (by unfold initial; rw [mem,b]; exact h.writes)
  have finish : seeded s = ((copiedAt (copiedAt (initial s) 0) 16).writeReg64 .x28 1#64).advancePC := by
    unfold initial at *
    rw [seeded,composition,run_append,run_append,path,reset_effect]
  rw [finish]
  refine ⟨keep.trans ?_,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) [Arrays.Keep,initial,copiedAt,State.setMem,State.setPC,
      State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  · change (runDecoded _ s).pc + 8#64 + 8#64 + 4#64 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) [copiedAt,State.setMem,State.setPC,State.advancePC,
      State.readReg64,State.writeReg64,RegFile.read,RegFile.write] at d ⊢
    exact d
  · simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  · change BatchInverse.Stored _ _ (copiedAt (copiedAt (initial s) 0) 16).mem _
    rw [ram,initial,a,b,mem]
    exact BatchInverse.stored_limbs _ _ ok rfl (readLimbs s.mem _)

#print axioms Seed.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
