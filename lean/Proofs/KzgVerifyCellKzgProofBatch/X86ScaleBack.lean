import Proofs.KzgVerifyCellKzgProofBatch.X86ScaleMulFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)

open Crypto.ChaCha20.X86_64 (execute)
def back (s : Cpu) := execute (code .back) s
def backLog (s : Cpu) := Native.eventsFor (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1751#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  data : Scaling.Progress l v y es (i+1) (byteView s.mem)
  idx : (Rows.index s).toNat = i
  live : s.ms = none
  target : canonical (c.base + 1671#64) = true
  rights : Grants c .back s

theorem Back.effect (h : Back c l v p y es u i s) :
    (back s).rip = c.base + 1671#64 ∧ Arrays.Keep s (back s) ∧
    (back s).mem = s.mem.writeSize .q (Rows.addr s) (Rows.index s + 1) ∧
    Rows.index (back s) = Rows.index s + 1 := by
  have target : canonical (s.rip + (-80#64)) = true := by
    rw [h.pc,BitVec.add_assoc];exact h.target
  simp only [back,Control.advance _ h.live target,Rows.increased _ h.live,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,Rows.index,Rows.addr,Crypto.X86_64.read64_write64]

theorem Back.path (h : Back c l v p y es u i s) : Path c s (backLog s) (back s) :=
  replay (c := c) .back s h.pc h.image h.rights

theorem Back.pair (h : Back c l v p y es u i s) (g : Back c l v p y es w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (back s) ∧ Path c t log (back t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Stack.body same).trans g.bank.sp.symm)
  have eq : backLog s = backLog t := by
    change Crypto.HMACSHA256.X86_64.rangeEvents (code .back) s = Crypto.HMACSHA256.X86_64.rangeEvents (code .back) t
    exact (Control.same_trace s t h.live g.live pc sp).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v p y es u i s) : (Rows.index (back s)).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega


theorem Back.outside (h : Back c l v p y es u i s) :
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (back s).mem) := by
  rw [h.effect.2.2.1,Crypto.X86_64.byteView_write64,Rows.addr,h.bank.sp]
  exact h.bank.room.localWrite _ 104#64 _ (by decide)

theorem Back.next (h : Back c l v p y es u i s) :
    Cursor c l v p y es u (i+1) (back s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,h.path.keeps_code c.text h.image,h.bank.move keep ?_,?_,h.nextIndex,
    keep.2.2.2.2.2.2.2.trans h.live⟩
  · intro d small
    rw [mem,Crypto.X86_64.byteView_write64,Rows.addr,h.bank.sp]
    exact Accumulator.write_keeps h.bank.room _ _ (a := 104) (by change _ ≤ 248;decide)
      (by change _ ≤ 248;omega) (by omega)
  · have r := h.bank.room
    have same := (r.space.unpublished h.outside).2.1
    exact h.data.move r (fun q hit _ => same q hit)

attribute [local irreducible] multiplied mulEntry

theorem MulSite.back (h : MulSite c l v p y es u i s) {log : Events}
    (ran : VerifyBlobKzgProofBatch.X86_64.Multiply.Run h.child log)
    (image : Installed c (multiplied c s))
    (target : canonical (c.base + 1671#64) = true) (rights : Grants c .back (multiplied c s)) :
    Back c l v p y es u i (multiplied c s) := by
  have keep := h.saved ran
  refine ⟨(h.returned ran).1,image,h.bank ran,h.data,?_,keep.2.2.2.2.2.2.2.trans h.factor.tick.live,target,rights⟩
  have eq := h.factor.tick.bank.room.localWord h.localFrame 104 (by decide)
  have ptr := keep.1.trans h.factor.tick.bank.sp
  have old := h.factor.tick.index
  rw [Rows.index,Rows.addr,h.factor.tick.bank.sp,byteView_read64] at old
  have idx : Rows.index (multiplied c s) = BitVec.ofNat 64 i := by
    rw [Rows.index,Rows.addr,ptr,byteView_read64]
    exact eq.trans old
  change (Rows.index (multiplied c s)).toNat = i
  rw [idx]
  have bound := h.factor.tick.lt
  have count := h.factor.tick.bank.count
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

#print axioms MulSite.back
#print axioms Back.effect
#print axioms Back.path
#print axioms Back.pair
#print axioms Back.nextIndex
#print axioms Back.outside
#print axioms Back.next
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Scale
