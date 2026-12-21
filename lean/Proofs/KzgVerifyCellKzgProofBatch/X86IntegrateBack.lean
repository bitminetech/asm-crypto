import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateSupply

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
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
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.ChaCha20.X86_64 (execute)
def back (s : Cpu) := execute (code .back) s
def backLog (s : Cpu) := Native.eventsFor (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (es : Array CosetEvals) (u : Cpu) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1534#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  data : Accumulator.Progress l v y es (i+1) (byteView s.mem)
  idx : (Rows.index s).toNat = i
  live : s.ms = none
  target : canonical (c.base + 1322#64) = true
  rights : Grants c .back s

theorem Back.effect (h : Back c l v p y es u i s) :
    (back s).rip = c.base + 1322#64 ∧ Arrays.Keep s (back s) ∧
    (back s).mem = s.mem.writeSize .q (Rows.addr s) (Rows.index s + 1) ∧
    Rows.index (back s) = Rows.index s + 1 := by
  have target : canonical (s.rip + (-212#64)) = true := by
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


theorem Continue.done (h : Continue c l v p y es u i 64 sum coeff s)
    (target : canonical (c.base + 1322#64) = true) (rights : Grants c .back s) :
    Back c l v p y es u i s := by
  refine ⟨h.pc,h.image,h.bank,h.data.finish,h.idx,h.live,target,rights⟩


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
    have col (z : Nat) (lt : z < 11) : Unchanged (byteView s.mem) (byteView (back s).mem) (Columns.area l v z) :=
      fun q hit => same q ((Columns.usable r.space.valid r.ready z lt).inside q hit)
    obtain ⟨a,eq,len,stored⟩ := h.data.result
    exact ⟨h.data.toSource.move r (Nat.le_refl _) (col 5 (by decide)) (col 7 (by decide))
      (fun _ _ lt q hit => col 4 (by decide) q (Accumulator.row_inside r lt q hit)),
      h.data.bound,a,eq,len,stored.keep len r (fun q hit => same q ((Accumulator.usable r).inside q hit))⟩

#print axioms Back.effect
#print axioms Back.path
#print axioms Back.pair
#print axioms Back.nextIndex
#print axioms Continue.done
#print axioms Back.outside
#print axioms Back.next
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
