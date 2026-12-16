import Proofs.KzgFft.ARMCopyTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.Kzg.BatchInverse (stored_transfer scaled)
open Crypto.HMACSHA256 (regionSlice)
variable {j : Nat} {z : Cursor}
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

theorem copy_target (u : At c s (.copy z)) : lowAddress s = (slot c.req.state (low (2^z.d) z.j)).base := by
  have i := (show LocatedPair c s z from u.data).lo
  simp only at i
  simp only [lowAddress,u.running.regs.vals,i,scaled,slot,regionSlice,Request.state]

theorem copy_source (u : At c s (.copy z)) : s.sp + 32#64 = (acc c.frame).base := by
  simp only [last_word,u.running.regs.stack]

theorem copy_blocks (u : At c s (.copy z)) (hj : (low (2^z.d) z.j) < c.req.n) :
    ReadBlock s.mem (s.sp + 32#64) ∧ WriteBlock s.mem (lowAddress s) := by
  have r := u.running.active.ready
  have o := r.layout.state hj
  rw [copy_source u,copy_target u]
  exact ⟨r.readable r.layout.accumulator.toBlock,r.writable o.toBlock (fun p hp => (o.writable p hp).symm)⟩

def copyEnd (s : State) := runDecoded copy s

theorem copy_step (u : At c s (.copy z)) (hj : (low (2^z.d) z.j) < c.req.n) :
    At c (copyEnd s) (.latch z) ∧ c.Path s (decodedEvents copy s) (copyEnd s) ∧
    Stored (slot c.req.state (low (2^z.d) z.j)) (view s) (view (copyEnd s)) (residue (view s) (acc c.frame).base) := by
  have h := u.running
  have r := h.active.ready
  have l := r.layout
  have input := l.accumulator
  have output := l.state hj
  have apart := (l.state_apart hj).2
  have src := copy_source u
  have dst := copy_target u
  obtain ⟨read,write⟩ := copy_blocks u hj
  have raw := copy_effect s (by rw [src];exact input.valid)
    (by rw [dst];exact output.valid) (by rw [src,dst];exact apart) read write
  rw [← show copyEnd s = runDecoded copy s from rfl] at raw
  have path : c.Path s (decodedEvents copy s) (copyEnd s) :=
    segment (r := .main) rfl fragments.copyOK u.pc r.code (raw.live.trans h.live)
  have store : Stored (slot c.req.state (low (2^z.d) z.j)) (view s) (view (copyEnd s))
      (residue (view s) (acc c.frame).base) := by
    have mem := raw.memory
    unfold view
    rw [mem,src,dst]
    exact stored_limbs _ _ output.valid output.width _
  have keep := Preserved.external l (fun p _ hx => store.frame p hx) (l.valid.dataSlot hj)
  have sp := raw.stack
  have vals : (copyEnd s).readReg64 .x19 = s.readReg64 .x19 := raw.stable 19#5 (by decide)
  have size : (copyEnd s).readReg64 .x20 = s.readReg64 .x20 := raw.stable 20#5 (by decide)
  have roots : (copyEnd s).readReg64 .x21 = s.readReg64 .x21 := raw.stable 21#5 (by decide)
  have flag : (copyEnd s).readReg64 .x22 = s.readReg64 .x22 := raw.stable 22#5 (by decide)
  have depth : (copyEnd s).readReg64 .x23 = s.readReg64 .x23 := raw.stable 23#5 (by decide)
  have stride : (copyEnd s).readReg64 .x24 = s.readReg64 .x24 := raw.stable 24#5 (by decide)
  have ix : (copyEnd s).readReg64 .x25 = s.readReg64 .x25 := raw.stable 25#5 (by decide)
  have run : Running c (copyEnd s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩,raw.live.trans h.live⟩
  refine ⟨⟨run,?_,?_⟩,path,store⟩
  · rw [raw.pc,u.pc,BitVec.add_assoc]
    apply congrArg (c.base + ·)
    simp only [offset]
    decide +kernel
  · have a : LocatedPair c s z := u.data
    exact (show PairRegs _ z.d z.m z.j from ⟨⟨depth.trans a.depth,stride.trans a.stride,a.fits⟩,ix.trans a.index⟩)

theorem scaleCopy_target (u : At c s (.scaleCopy j)) : scaleAddress s = (slot c.req.state (j)).base := by
  have i : s.readReg64 .x25 = BitVec.ofNat 64 j := u.data
  simp only [scaleAddress,u.running.regs.vals,i,scaled,slot,regionSlice,Request.state]

theorem scaleCopy_source (u : At c s (.scaleCopy j)) : s.sp = (temp c.frame).base := by
  simp only [temp,Stack.product,u.running.regs.stack]

theorem scaleCopy_blocks (u : At c s (.scaleCopy j)) (hj : (j) < c.req.n) :
    ReadBlock s.mem (s.sp) ∧ WriteBlock s.mem (scaleAddress s) := by
  have r := u.running.active.ready
  have o := r.layout.state hj
  rw [scaleCopy_source u,scaleCopy_target u]
  exact ⟨r.readable r.layout.temporary.toBlock,r.writable o.toBlock (fun p hp => (o.writable p hp).symm)⟩

def scaleCopyEnd (s : State) := runDecoded scaleCopy s

theorem scaleCopy_step (u : At c s (.scaleCopy j)) (hj : (j) < c.req.n) :
    At c (scaleCopyEnd s) (.scaleLatch j) ∧ c.Path s (decodedEvents scaleCopy s) (scaleCopyEnd s) ∧
    Stored (slot c.req.state (j)) (view s) (view (scaleCopyEnd s)) (residue (view s) (temp c.frame).base) := by
  have h := u.running
  have r := h.active.ready
  have l := r.layout
  have input := l.temporary
  have output := l.state hj
  have apart := (l.state_apart hj).1
  have src := scaleCopy_source u
  have dst := scaleCopy_target u
  obtain ⟨read,write⟩ := scaleCopy_blocks u hj
  have raw := scale_effect s h.aligned read write
  rw [← show scaleCopyEnd s = runDecoded scaleCopy s from rfl] at raw
  have path : c.Path s (decodedEvents scaleCopy s) (scaleCopyEnd s) :=
    segment (r := .main) rfl fragments.scaleCopyOK u.pc r.code (raw.live.trans h.live)
  have store : Stored (slot c.req.state (j)) (view s) (view (scaleCopyEnd s))
      (residue (view s) (temp c.frame).base) := by
    have mem := raw.memory
    unfold view
    rw [mem,src,dst]
    exact stored_limbs _ _ output.valid output.width _
  have keep := Preserved.external l (fun p _ hx => store.frame p hx) (l.valid.dataSlot hj)
  have sp := raw.stack
  have vals : (scaleCopyEnd s).readReg64 .x19 = s.readReg64 .x19 := raw.stable 19#5 (by decide)
  have size : (scaleCopyEnd s).readReg64 .x20 = s.readReg64 .x20 := raw.stable 20#5 (by decide)
  have roots : (scaleCopyEnd s).readReg64 .x21 = s.readReg64 .x21 := raw.stable 21#5 (by decide)
  have flag : (scaleCopyEnd s).readReg64 .x22 = s.readReg64 .x22 := raw.stable 22#5 (by decide)
  have ix : (scaleCopyEnd s).readReg64 .x25 = s.readReg64 .x25 := raw.stable 25#5 (by decide)
  have run : Running c (scaleCopyEnd s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩,raw.live.trans h.live⟩
  refine ⟨⟨run,?_,?_⟩,path,store⟩
  · rw [raw.pc,u.pc,BitVec.add_assoc]
    apply congrArg (c.base + ·)
    simp only [offset]
    decide +kernel
  · exact ix.trans u.data

#print axioms copy_step
#print axioms scaleCopy_step
end Crypto.Kzg.Fft.ARM64
