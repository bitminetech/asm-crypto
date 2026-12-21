import Proofs.KzgVerifyCellKzgProofBatch.X86ClearIndex

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
open Blocks (Context Installed)
open Crypto.Baseline (Address)
open X86 Crypto.X86_64
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

variable {c : Context} {s t : Cpu} {q : Address} {n : Nat}
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Table (Prefix Room)
open Totals (Batch area)
open Combination (word)

variable {v : Input} {l : Layout} {p : Prefix} {a : Values} {u w : Cpu} {log : Events}

structure Start (c : Context) (q : Address) (n : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 993#64
  image : Installed c s
  count : word s 88 = BitVec.ofNat 64 n
  dest : word s 48 = q
  fit : 32*n < 2^64
  live : s.ms = none
  df : s.flags.df = false
  rights : Grants c .setup s
  fetch : ∀ p, DataByte ⟨false,c.base + 1009#64,2⟩ p → canonical p = true ∧ c.auth.executable p
  write : ∀ i < 32*n, canonical (q + BitVec.ofNat 64 i) = true ∧ c.auth.writable (q + BitVec.ofNat 64 i)

attribute [local irreducible] setup index

theorem Start.scale (h : Start c q n s) :
    word s 88 <<< 5 = BitVec.ofNat 64 (32*n) := by
  rw [h.count,BitVec.ofNat_mul]
  bv_omega

theorem Start.path (h : Start c q n s) :
    Path c s (Native.eventsFor (code .setup) s) (setup s) := by
  unfold setup
  exact lift (blocks_replay .setup s h.pc h.image h.rights)

theorem Start.cursor (h : Start c q n s) : Cursor c q (32*n) (setup s) := by
  have bound : (word s 88 <<< 5).toNat = 32*n := by
    rw [h.scale,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.fit]
  obtain ⟨keep,_,pc,dst,count,zero,df⟩ := setup_effect s h.live
  refine ⟨?_,h.path.keeps_code c.text h.image,keep.2.2.2.2.2.2.2.trans h.live,df.trans h.df,zero,
    dst.trans h.dest,?_,h.fetch,h.write⟩
  · rw [pc,h.pc,BitVec.add_assoc]; rfl
  · rw [count,bound]

theorem Start.effect (h : Start c q n s) :
    Arrays.Keep s (setup s) ∧ (setup s).mem = s.mem :=
  ⟨(setup_effect s h.live).1,(setup_effect s h.live).2.1⟩

#print axioms Start.scale
#print axioms Start.path
#print axioms Start.cursor
#print axioms Start.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear
