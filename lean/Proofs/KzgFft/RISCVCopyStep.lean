import Proofs.KzgFft.RISCVCopyTrace

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.Kzg.BatchInverse (stored_transfer scaled)
open Crypto.HMACSHA256 (regionSlice)
variable {j : Nat} {z : Cursor}

theorem copy_target (u : At c s (.copy z)) : dest s false = (slot c.req.state (low (2^z.d) z.j)).base := by
  have i := (show LocatedPair c s z from u.data).lo
  simp only at i
  simp only [dest,if_true,if_false,Bool.false_eq_true,u.running.regs.vals,i,scaled,slot,regionSlice,Request.state]
  exact BitVec.add_comm _ _

theorem copy_source (u : At c s (.copy z)) : source s false = (acc c.frame).base := by
  simp only [source,Bool.false_eq_true,if_false,if_true,last_word,u.running.regs.stack]

def copyEnd (s : CPU) := runCode (transfer false) s

theorem copy_step (u : At c s (.copy z)) (hj : (low (2^z.d) z.j) < c.req.n) :
    At c (copyEnd s) (.latch z) ∧ c.Path s (moveEvents false s) (copyEnd s) ∧
    Stored (slot c.req.state (low (2^z.d) z.j)) (view s) (view (copyEnd s)) (residue (view s) (acc c.frame).base) := by
  have h := u.running
  have r := h.active.ready
  have l := r.layout
  have input := l.accumulator
  have output := l.state hj
  have apart := (l.state_apart hj).2
  have src := copy_source u
  have dst := copy_target u
  have raw := copy_effect s false
  rw [← show copyEnd s = runCode (transfer false) s from rfl] at raw
  have path : c.Path s (moveEvents false s) (copyEnd s) :=
    transfer_path false r u.pc input.toBlock output src dst
  have store : Stored (slot c.req.state (low (2^z.d) z.j)) (view s) (view (copyEnd s))
      (residue (view s) (acc c.frame).base) := by
    have mem := raw.memory
    unfold view
    rw [mem,src,dst]
    exact stored_transfer _ _ _ input.valid output.valid input.width output.width apart
  have keep := Preserved.external l (fun p _ hx => store.frame p hx) (l.valid.dataSlot hj)
  have sp := raw.stable 2#5 (by unfold saved;decide +kernel)
  have vals := raw.stable 9#5 (by unfold saved;decide +kernel)
  have size := raw.stable 18#5 (by unfold saved;decide +kernel)
  have roots := raw.stable 19#5 (by unfold saved;decide +kernel)
  have flag := raw.stable 20#5 (by unfold saved;decide +kernel)
  have depth := raw.stable 21#5 (by unfold saved;decide +kernel)
  have stride := raw.stable 22#5 (by unfold saved;decide +kernel)
  have ix := raw.stable 23#5 (by unfold saved;decide +kernel)
  have run : Running c (copyEnd s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩⟩
  refine ⟨⟨run,?_,?_⟩,path,store⟩
  · rw [raw.pc,u.pc,BitVec.add_assoc]
    apply congrArg (c.base + ·)
    simp only [offset]
    decide +kernel
  · have a : LocatedPair c s z := u.data
    exact (show PairRegs _ z.d z.m z.j from ⟨⟨depth.trans a.depth,stride.trans a.stride,a.fits⟩,ix.trans a.index⟩)

theorem scaleCopy_target (u : At c s (.scaleCopy j)) : dest s true = (slot c.req.state (j)).base := by
  have i : s.reg 23#5 = BitVec.ofNat 64 j := u.data
  simp only [dest,if_true,if_false,Bool.false_eq_true,u.running.regs.vals,i,scaled,slot,regionSlice,Request.state]
  exact BitVec.add_comm _ _

theorem scaleCopy_source (u : At c s (.scaleCopy j)) : source s true = (temp c.frame).base := by
  simp only [source,Bool.false_eq_true,if_false,if_true,temp,Stack.product,u.running.regs.stack]

def scaleCopyEnd (s : CPU) := runCode (transfer true) s

theorem scaleCopy_step (u : At c s (.scaleCopy j)) (hj : (j) < c.req.n) :
    At c (scaleCopyEnd s) (.scaleLatch j) ∧ c.Path s (moveEvents true s) (scaleCopyEnd s) ∧
    Stored (slot c.req.state (j)) (view s) (view (scaleCopyEnd s)) (residue (view s) (temp c.frame).base) := by
  have h := u.running
  have r := h.active.ready
  have l := r.layout
  have input := l.temporary
  have output := l.state hj
  have apart := (l.state_apart hj).1
  have src := scaleCopy_source u
  have dst := scaleCopy_target u
  have raw := copy_effect s true
  rw [← show scaleCopyEnd s = runCode (transfer true) s from rfl] at raw
  have path : c.Path s (moveEvents true s) (scaleCopyEnd s) :=
    transfer_path true r u.pc input.toBlock output src dst
  have store : Stored (slot c.req.state (j)) (view s) (view (scaleCopyEnd s))
      (residue (view s) (temp c.frame).base) := by
    have mem := raw.memory
    unfold view
    rw [mem,src,dst]
    exact stored_transfer _ _ _ input.valid output.valid input.width output.width apart
  have keep := Preserved.external l (fun p _ hx => store.frame p hx) (l.valid.dataSlot hj)
  have sp := raw.stable 2#5 (by unfold saved;decide +kernel)
  have vals := raw.stable 9#5 (by unfold saved;decide +kernel)
  have size := raw.stable 18#5 (by unfold saved;decide +kernel)
  have roots := raw.stable 19#5 (by unfold saved;decide +kernel)
  have flag := raw.stable 20#5 (by unfold saved;decide +kernel)
  have ix := raw.stable 23#5 (by unfold saved;decide +kernel)
  have run : Running c (scaleCopyEnd s) := ⟨h.active.step path keep,
      ⟨sp.trans h.regs.stack,vals.trans h.regs.vals,size.trans h.regs.size,roots.trans h.regs.roots,flag.trans h.regs.flag⟩⟩
  refine ⟨⟨run,?_,?_⟩,path,store⟩
  · rw [raw.pc,u.pc,BitVec.add_assoc]
    apply congrArg (c.base + ·)
    simp only [offset]
    decide +kernel
  · exact ix.trans u.data

#print axioms copy_step
#print axioms scaleCopy_step
end Crypto.Kzg.Fft.RISCV64
