import Proofs.KzgVerifyCellKzgProofBatch.InterpolationSpace
import Proofs.KzgVerifyCellKzgProofBatch.X86ResetSetup

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)
open private zero_rax from Proofs.KzgVerifyCellKzgProofBatch.X86KeyCompare

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix)
open Accumulator (area)
open Clear (Path)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values}
  {s t u w : Cpu} {log : Events}

structure Start (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (u s : Cpu) : Prop where
  prior : Shift.Done c l v p y u s
  rights : Grants c .setup s
  df : s.flags.df = false
  fetch : ∀ p, DataByte ⟨false,c.base + 1311#64,2⟩ p → canonical p = true ∧ c.auth.executable p
  write : ∀ i < 2048, canonical ((area l v).base + BitVec.ofNat 64 i) = true ∧
    c.auth.writable ((area l v).base + BitVec.ofNat 64 i)

attribute [local irreducible] setup

theorem Start.path (h : Start c l v p y u s) :
    Path c s (Native.eventsFor (code .setup) s) (setup s) := by
  unfold setup
  exact Clear.lift (blocks_replay .setup s h.prior.pc h.prior.image h.rights)

theorem Start.cursor (h : Start c l v p y u s) :
    Cursor c (area l v).base 2048 (setup s) := by
  obtain ⟨keep,_,pc,dst,count,zero,df⟩ := setup_effect s h.prior.live
  refine ⟨?_,h.path.keeps_code c.text h.prior.image,keep.2.2.2.2.2.2.2.trans h.prior.live,
    df.trans h.df,zero,?_,?_,h.fetch,h.write⟩
  · rw [pc,h.prior.pc,BitVec.add_assoc]; rfl
  · rw [dst,h.prior.bank.work,Accumulator.base]; rfl
  · rw [count]; rfl

#print axioms Start.path
#print axioms Start.cursor
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
