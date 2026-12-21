import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerCopy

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

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : State}

open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Kzg.BatchInverse.ARM64 (literal_events blockEvents copied_effect)

def seedEvents (s : State) := decodedEvents (code .seed) s

theorem Seed.run (h : Seed c l v k s) : Path c s (seedEvents s) (seeded s) :=
  replay (c := c) .seed s h.pc h.image (h.effect.1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem selectOps_trace (s t : State) (a : s.spAligned = true) (b : t.spAligned = true)
    (r : s.mem.canRead (s.sp + 40#64) 8 = true) (q : t.mem.canRead (t.sp + 40#64) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents selectOps s = decodedEvents selectOps t := by
  simp [State.spAligned] at a b
  simp (config := {decide := true}) [selectOps,decodedEvents,instructionObservation,dataAccesses,
    State.spAligned,a,b,r,q,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc]
  all_goals simp [pc,sp]

def beforeReset (s : State) := runDecoded (selectOps ++ (copyAt 0 ++ copyAt 16)) s

theorem Seed.record (h : Seed c l v k s) :
    seedEvents s = decodedEvents selectOps s ++
      blockEvents (c.base+712#64) s.sp (literal c.base) (cell l v 0).base true ++
      decodedEvents reset (beforeReset s) ∧
    (beforeReset s).pc = c.base+728#64 ∧ (beforeReset s).sp = s.sp := by
  obtain ⟨a,b,_,pc,mem,keep⟩ := selected s _ h.pc h.align h.grant
  have sp := keep.1
  rw [h.dest] at b
  have c := copied_effect (runDecoded selectOps s) (by rw [a];exact h.pool.valid)
    (by rw [b];exact (location h.room h.pos).1) (by rw [a,b];exact free h.room h.pos h.pool)
    (by rw [mem,a];exact h.reads) (by rw [mem,b];exact h.writes)
  refine ⟨?_,?_,?_⟩
  · rw [seedEvents,composition,decodedEvents_append,decodedEvents_append,literal_events _
      (by rw [mem,a];exact h.reads) (by rw [mem,b];exact h.writes),pc,sp,a,b];rfl
  · rw [beforeReset,run_append,c.pc,pc,BitVec.add_assoc];rfl
  · rw [beforeReset,run_append,c.stack,sp]

theorem Seed.trace (h : Seed c l v k s) (g : Seed c l v k t)
    (stack : s.sp = t.sp) :
    seedEvents s = seedEvents t := by
  obtain ⟨l,pc,sp⟩ := h.record
  obtain ⟨k,pc',sp'⟩ := g.record
  rw [l,k,selectOps_trace _ _ h.align g.align h.grant g.grant (h.pc.trans g.pc.symm) stack]
  simp (config := {decide := true}) [reset,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.writeReg,State.writeReg64,
    State.advancePC,pc,pc',sp,sp',stack]

theorem Seed.paired (h : Seed c l v k s) (g : Seed c l v k t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (seeded s) ∧ Path c t log (seeded t) ∧ log.length = 9 :=
  ⟨_,h.run,(h.trace g sp).symm ▸ g.run,rfl⟩

#print axioms Seed.trace
#print axioms Seed.run
#print axioms Seed.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
