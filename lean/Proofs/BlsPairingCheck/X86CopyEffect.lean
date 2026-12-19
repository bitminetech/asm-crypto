import Proofs.BlsPairingCheck.X86CopyReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)

structure CopiedWord (l : Layout) (base : Word) (i n k j : Nat) (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  wrote : memory t = BlsPairingCheck.transfer l (memory s) j
  ptrs : Pointers l i n k t
  pc : t.rip = base + BitVec.ofNat 64 (copyAt (j+1))
  idx : Index l (j+1) t

theorem Cursor.move_word (h : Cursor start auth l 872 i n k s) (idx : Index l j s) (hj : j < 72) :
    CopiedWord l start.rip i n k j s (execute wordCode s) := by
  let mid := execute copyBody s
  obtain ⟨mem,pc,live,idx',keep,flags⟩ := word_body s h.active.live
  have pos : mid.rip = start.rip + 895#64 := by
    unfold mid
    rw [pc,h.pc,BitVec.add_assoc]
    rfl
  have jump : canonical (mid.rip + BitVec.ofNat 64 2 + (-25#64)) = true := by
    rw [pos,BitVec.add_assoc,BitVec.add_assoc]
    exact h.active.copy_target
  have eq : execute wordCode s = X86.step ⟨.jcc .ne (-25#64),2⟩ mid := rfl
  rw [eq,step_jcc _ _ (show mid.ms = none from live) (fun _ => jump)]
  have p := h.ptrs
  have next : mid.regs.get .rax = BitVec.ofNat 64 (8*(j+1)) := by
    rw [show mid.regs.get .rax = _ from idx',idx.idx,Nat.mul_succ,BitVec.ofNat_add]
  have flag : mid.flags.zf = decide (j+1 = 72) := by
    rw [show mid.flags.zf = _ from flags,idx.idx]
    simp only [show BitVec.ofNat 64 (8*j) + 8#64 = 576#64 ↔ j+1 = 72 from finished_copy ⟨j,hj⟩]
  refine ⟨⟨keep .rsp (by decide) (by decide),live.trans h.active.live.symm⟩,?_,
    ⟨(keep .rbp (by decide) (by decide)).trans p.work,(keep .r12 (by decide) (by decide)).trans p.output,
     (keep .r13 (by decide) (by decide)).trans p.remaining,(keep .r14 (by decide) (by decide)).trans p.current,
     (keep .r15 (by decide) (by decide)).trans p.count⟩,?_,⟨next⟩⟩
  · change Crypto.X86_64.byteView mid.mem = _
    rw [show mid.mem = _ from mem,Crypto.X86_64.byteView_write64,Crypto.X86_64.byteView_read64,
      p.work,idx.idx,BitVec.add_assoc l.work _ 576#64,BitVec.add_comm _ 576#64,← BitVec.add_assoc]
    rfl
  · by_cases last : j+1 = 72 <;> simp [Cc.eval,flag,pos,copyAt,last,BitVec.add_assoc]

#print axioms Cursor.move_word

end Crypto.BlsPairingCheck.X86_64
