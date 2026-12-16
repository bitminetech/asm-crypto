import Proofs.KzgFft.X86CopyTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.Kzg.BatchInverse (stored_transfer scaled)
open Crypto.HMACSHA256 (regionSlice)
variable {j : Nat} {z : Cursor}

theorem copy_target (u : At c s (.copy z)) : localWord s 40 = (slot c.req.state (low (2^z.d) z.j)).base := by
  exact (show LocatedPair c s z from u.data).lo

theorem copy_source (u : At c s (.copy z)) : s.regs.get .rsp + 56#64 = (acc c.frame).base := by
  simp only [last_word,u.running.regs.stack]

def copyEnd (s : Cpu) := execute copy s

theorem copy_step (u : At c s (.copy z)) (hj : (low (2^z.d) z.j) < c.req.n) :
    At c (copyEnd s) (.latch z) ∧ c.Path s (parentTrace copy s) (copyEnd s) ∧
    Stored (slot c.req.state (low (2^z.d) z.j)) (view s) (view (copyEnd s)) (residue (view s) (acc c.frame).base) := by
  have h := u.running
  have r := h.active.ready
  have l := r.layout
  have input := l.accumulator
  have output := l.state hj
  have apart := (l.state_apart hj).2
  have src := copy_source u
  have dst := copy_target u
  have raw := copy_effect s h.live
  rw [← show copyEnd s = execute copy s from rfl] at raw
  have path : c.Path s (parentTrace copy s) (copyEnd s) :=
    .main (fragment_replay (fragments c.adx).copyOK u.pc r.code r.rights (copy_grants h hj dst) raw.live)
  have store : Stored (slot c.req.state (low (2^z.d) z.j)) (view s) (view (copyEnd s))
      (residue (view s) (acc c.frame).base) := by
    have mem := raw.memory
    unfold localWord at dst
    unfold view
    rw [mem,src,dst]
    exact stored_transfer _ _ _ input.valid output.valid input.width output.width apart
  have keep := Preserved.external l (fun p _ hx => store.frame p hx) (l.valid.dataSlot hj)
  have sp := raw.stable .rsp (by decide) (by decide)
  have vals := raw.stable .rbx (by decide) (by decide)
  have size := raw.stable .rbp (by decide) (by decide)
  have roots := raw.stable .r12 (by decide) (by decide)
  have flag := raw.stable .r13 (by decide) (by decide)
  have depth := raw.stable .r14 (by decide) (by decide)
  have stride := raw.stable .r15 (by decide) (by decide)
  have run : Running c (copyEnd s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩,raw.live,h.target,h.resume⟩
  refine ⟨⟨run,?_,?_⟩,path,store⟩
  · rw [raw.pc,u.pc,BitVec.add_assoc]
    apply congrArg (c.base + ·)
    simp only [offset]
    decide +kernel
  · have a : LocatedPair c s z := u.data
    have x := space l (d := 32) (by decide) (by decide)
    have ix := x.keep h.regs run.regs (fun p hp => store.frame p
      (fun hit => l.apart p (.inr (l.valid.dataSlot hj p hit)) (x.inside p hp)))
    exact (show PairRegs _ z.d z.m z.j from ⟨⟨depth.trans a.depth,stride.trans a.stride,a.fits⟩,ix.trans a.index⟩)

theorem scaleCopy_target (u : At c s (.scaleCopy j)) : scaleAddress s = (slot c.req.state (j)).base := by
  have i : s.regs.get .r14 = BitVec.ofNat 64 j := u.data
  simp only [scaleAddress,u.running.regs.vals,i,scaled,slot,regionSlice,Request.state]
  exact BitVec.add_comm _ _

theorem scaleCopy_source (u : At c s (.scaleCopy j)) : s.regs.get .rsp = (temp c.frame).base := by
  simp only [temp,Stack.product,u.running.regs.stack]

def scaleCopyEnd (s : Cpu) := execute scaleCopy s

theorem scaleCopy_step (u : At c s (.scaleCopy j)) (hj : (j) < c.req.n) :
    At c (scaleCopyEnd s) (.scaleLatch j) ∧ c.Path s (parentTrace scaleCopy s) (scaleCopyEnd s) ∧
    Stored (slot c.req.state (j)) (view s) (view (scaleCopyEnd s)) (residue (view s) (temp c.frame).base) := by
  have h := u.running
  have r := h.active.ready
  have l := r.layout
  have input := l.temporary
  have output := l.state hj
  have apart := (l.state_apart hj).1
  have src := scaleCopy_source u
  have dst := scaleCopy_target u
  have raw := scale_effect s h.live
  rw [← show scaleCopyEnd s = execute scaleCopy s from rfl] at raw
  have path : c.Path s (parentTrace scaleCopy s) (scaleCopyEnd s) :=
    .main (fragment_replay (fragments c.adx).scaleCopyOK u.pc r.code r.rights (scaleCopy_grants h hj dst) raw.live)
  have store : Stored (slot c.req.state (j)) (view s) (view (scaleCopyEnd s))
      (residue (view s) (temp c.frame).base) := by
    have mem := raw.memory
    unfold view
    unfold scaleAddress at dst
    rw [mem,src,dst]
    exact stored_transfer _ _ _ input.valid output.valid input.width output.width apart
  have keep := Preserved.external l (fun p _ hx => store.frame p hx) (l.valid.dataSlot hj)
  have sp := raw.stable .rsp (by decide) (by decide)
  have vals := raw.stable .rbx (by decide) (by decide)
  have size := raw.stable .rbp (by decide) (by decide)
  have roots := raw.stable .r12 (by decide) (by decide)
  have flag := raw.stable .r13 (by decide) (by decide)
  have depth := raw.stable .r14 (by decide) (by decide)
  have run : Running c (scaleCopyEnd s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩,raw.live,h.target,h.resume⟩
  refine ⟨⟨run,?_,?_⟩,path,store⟩
  · rw [raw.pc,u.pc,BitVec.add_assoc]
    apply congrArg (c.base + ·)
    simp only [offset]
    decide +kernel
  · exact depth.trans u.data

#print axioms copy_step
#print axioms scaleCopy_step
end Crypto.Kzg.Fft.X86_64
