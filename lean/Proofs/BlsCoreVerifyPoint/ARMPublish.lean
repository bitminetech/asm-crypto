import Proofs.BlsSkToPk.Staged
import Proofs.BlsCoreVerifyPoint.ARMHashRoute

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

theorem Progress.header_path (p : Entry l msg dst base a)
    (h : Progress l msg base a s (writeOffset true)) :
    LinkedExecution (imageAt base) s (Wrapper.writeEvents true (base + BitVec.ofNat 64 (writeOffset true)) (stack a).body l.work.base) (updated true s) := by
  have whereTo : writeDest true s = l.work.base := h.regs.dest true
  have f := h.effect p
  have grant : s.mem.canWrite (writeDest true s) 8 = true := by
    rw [whereTo]
    exact (retained_write_all f.access l.work.base 8).trans p.header
  have run := Wrapper.write_linked (base := base) true s h.pc h.regs.live (p.image _ f) grant
  rw [whereTo,h.pc,h.regs.stack] at run
  exact run

theorem Trail_header (h : Space l k) (room : 16 ≤ k.own) (m : Arm64.Memory) :
    Trail l k m (m.write64 l.work.base 2) := by
  apply Trail.local_write h room (.store _ _ _)
  intro u outside _
  apply BlsPairingCheck.outside_store _ _ h.layout.header_valid
  intro hit
  apply outside
  apply h.layout.inside .header
  rw [Layout.header]
  exact hit

theorem Progress.publish (p : Entry l msg dst base a) (h : Progress l msg base a s (writeOffset true)) :
    Progress l msg base a (updated true s) CallSite.pair.start ∧
      memory (updated true s) = (memory s).write64 l.work.base 2 := by
  obtain ⟨regs,pc,mem⟩ := h.regs.write true h.pc
  have result : memory (updated true s) = (memory s).write64 l.work.base 2 := mem
  exact ⟨⟨regs,pc,by rw [result];exact h.trail.trans (Trail_header p.inputs.space (by change 16 ≤ 112;decide) _)⟩,result⟩

theorem moved_both (h : Moved l msg base a s t .generator) {u : State}
    (j : Moved l msg base a t u .one) :
    memory u = install (memory s) l.g (fromPtr l base .generator) (fromPtr l base .one) := by
  have eq : toPtr l .one = l.g + 96#64 := by
    unfold toPtr Layout.g
    rw [BitVec.add_assoc]
    rfl
  rw [j.contents,h.contents,resultMem,resultMem,eq]
  rfl

structure Published (l : Layout) (msg : Input l.hash l.msg) (base : Address) (a s : State) : Prop where
  progress : Progress l msg base a s CallSite.pair.start
  data : BlsCoreVerifyPoint.Ready l (memory s) (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a))
  exactPoint : BlsHashToG2Point.ExactOutput l.hash (memory s)

theorem ToGenerator.publish (p : Entry l msg dst base a) (m : Materials l base a)
    (h : ToGenerator l msg base a s) (first : Moved l msg base a s t .generator)
    {u : State} (last : Moved l msg base a t u .one) :
    Published l msg base a (updated true u) := by
  have f := h.progress.effect p
  have lit := m.literals.move m.xy.valid m.one.valid (f.keep m.xy) (f.keep m.one)
  have result := h.ready.ready p.inputs.space.layout h.answer lit m.one.valid m.one.work
  obtain ⟨g,out⟩ := (show Progress l msg base a u (writeOffset true) from last.progress).publish p
  refine ⟨g,by rw [out,moved_both first last];exact result,?_⟩
  obtain ⟨x,y,roots,pt⟩ := h.exactPoint
  have keep := publish_keeps p.inputs.space.layout (memory s) (fromPtr l base .generator)
    (fromPtr l base .one) (a := .hash) (by decide) (by decide)
  rw [out,moved_both first last]
  exact ⟨x,y,roots,pt.preserve (p.inputs.space.layout.slot .hash) keep⟩

#print axioms Progress.header_path
#print axioms Trail_header
#print axioms Progress.publish
#print axioms moved_both
#print axioms ToGenerator.publish

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
