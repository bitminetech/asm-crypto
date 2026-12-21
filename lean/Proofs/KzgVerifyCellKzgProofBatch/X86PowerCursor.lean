import Proofs.KzgVerifyCellKzgProofBatch.X86PowerControl

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Region Address)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell base location free)
open VerifyBlobKzgProofBatch.Weights (Literal)
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words inserted_regs inserted_pc inserted_live)

open Table (Prefix Slots Room)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (inside)
open VerifyBlobKzgProofBatch.StackSlots (other)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Cursor (c : Context) (l : Layout) (v : Input) (k : Stack) (p : Prefix)
    (x : Fr) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 876#64
  image : Installed c s
  bank : Bank l v k p s
  data : Progress l v x i (byteView s.mem)
  pos : 0 < i
  idx : (Rows.index s).toNat = i
  live : s.ms = none

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {s t : Cpu} {x : Fr} {p : Prefix} {i : Nat}

theorem Seed.start (h : Seed c l v k s) (b : Bank l v k p s) (start : Progress l v x 0 (byteView s.mem)) :
    Cursor c l v k p x 1 (seeded s) := by
  refine ⟨h.effect.2.1,h.run.keeps_code c.text h.image,h.bank b,h.progress start,by decide,
    ?_,h.effect.1.2.2.2.2.2.2.2.trans h.live⟩
  rw [Rows.index,Rows.addr,h.effect.1.1,h.effect.2.2.1]
  change ((copied s).mem.writeSize .q (counter s) 1#64 |>.readSize .q (counter s)).toNat = 1
  rw [Crypto.X86_64.read64_write64];rfl

def tested (s : Cpu) := execute (code .test) s

structure Test (c : Context) (s : Cpu) : Prop where
  target : canonical (s.rip + 48#64) = true
  rights : Grants c .test s

theorem Cursor.effect (h : Cursor c l v k p x i s) (a : Test c s) :
    Arrays.Keep s (tested s) ∧ (tested s).mem = s.mem ∧
    (tested s).rip = c.base + (if i < v.commitments.size then 888#64 else 924#64) ∧
    (tested s).regs.get .rax = Rows.index s := by
  rw [tested,Control.branch _ h.live a.target,h.idx,h.bank.count,h.pc]
  split <;> simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne,BitVec.add_assoc]

theorem Cursor.path (h : Cursor c l v k p x i s) (a : Test c s) :
    Path c s (Native.eventsFor (code .test) s) (tested s) := by
  exact replay (c := c) .test s h.pc h.image a.rights

theorem Cursor.pair (h : Cursor c l v k p x i s) (g : Cursor c l v k p x i t)
    (a : Test c s) (b : Test c t) :
    ∃ log, Path c s log (tested s) ∧ Path c t log (tested t) ∧ log.length = 3 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans g.bank.sp.symm
  have eq : Native.eventsFor (code .test) s = Native.eventsFor (code .test) t := by
    change rangeEvents (code .test) s = rangeEvents (code .test) t
    exact (Control.same_trace s t h.live g.live pc sp).1
  exact ⟨_,h.path a,eq.symm ▸ g.path b,rfl⟩

#print axioms Seed.start
#print axioms Cursor.effect
#print axioms Cursor.path
#print axioms Cursor.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
