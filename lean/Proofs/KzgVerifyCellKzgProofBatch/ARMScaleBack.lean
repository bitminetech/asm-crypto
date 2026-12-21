import Proofs.KzgVerifyCellKzgProofBatch.ARMScaleMulFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open EthLib.Cryptography.Bls (Fr)

open Crypto.HMACSHA256.ARM64 (decodedEvents)
def back (s : State) := runDecoded (code .back) s
def backLog (s : State) := decodedEvents (code .back) s

structure Back (c : Context) (l : Layout) (v : Input) (p : Prefix)
    (y : Values) (es : Array CosetEvals) (u : State) (i : Nat) (s : State) : Prop where
  pc : s.pc = c.base + 1404#64
  image : Installed c s
  bank : Clear.Bank l v p u s
  data : Scaling.Progress l v y es (i+1) s.mem
  sum : s.readReg64 .x28 = (Accumulator.temporary l v).base
  idx : (s.readReg64 .x27).toNat = i
  live : s.status = .Running

theorem Back.effect (h : Back c l v p y es u i s) :
    (back s).pc = c.base + 1352#64 ∧ Arrays.Keep s (back s) ∧
    (back s).mem = s.mem ∧
    (back s).readReg64 .x27 = s.readReg64 .x27 + 1 := by
  simp only [back,Control.advance,h.pc,BitVec.add_assoc]
  simp (config := {decide := true}) [Arrays.Keep,State.setPC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read]

theorem Back.path (h : Back c l v p y es u i s) : Path c s (backLog s) (back s) :=
  replay (c := c) .back s h.pc h.image (h.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.live)

theorem Back.pair (h : Back c l v p y es u i s) (g : Back c l v p y es w i t)
    (same : stack u = stack w) :
    ∃ log, Path c s log (back s) ∧ Path c t log (back t) ∧ log.length = 2 := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.bank.sp.trans ((congrArg Stack.body same).trans g.bank.sp.symm)
  have idx := BitVec.eq_of_toNat_eq (h.idx.trans g.idx.symm)
  have count := BitVec.eq_of_toNat_eq (h.bank.count.trans g.bank.count.symm)
  have eq : backLog s = backLog t := (Control.same_trace s t pc sp idx count).2
  exact ⟨_,h.path,eq.symm ▸ g.path,rfl⟩

theorem Back.nextIndex (h : Back c l v p y es u i s) : ((back s).readReg64 .x27).toNat = i+1 := by
  have bound := h.data.bound
  have count := h.bank.count
  rw [h.effect.2.2.2,BitVec.toNat_add,h.idx]
  change (i + 1) % 2^64 = i+1
  omega


theorem Back.outside (h : Back c l v p y es u i s) :
    Layout.StackOnly (stack u) s.mem (back s).mem := by
  rw [h.effect.2.2.1];exact fun _ _ => rfl

theorem Back.next (h : Back c l v p y es u i s) :
    Cursor c l v p y es u (i+1) (back s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.effect
  refine ⟨pc,Blocks.keep h.path h.image,h.bank.move keep ?_,?_,?_,h.nextIndex,keep.2.2.2.2.2.2.2.2.2.trans h.live⟩
  · rw [mem];exact fun _ _ => rfl
  · rw [mem];exact h.data
  · simp (config := {decide := true}) [back,Control.advance,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
    exact h.sum

attribute [local irreducible] multiplied mulEntry

theorem MulSite.back (h : MulSite c l v p y es u i s) {log : Events}
    (ran : VerifyBlobKzgProofBatch.ARM64.Multiply.Run h.child log)
    (image : Installed c (multiplied c s)) :
    Back c l v p y es u i (multiplied c s) := by
  have keep := h.saved ran
  refine ⟨(h.returned ran).1,image,h.bank ran,h.data,keep.2.2,?_,keep.1.2.2.2.2.2.2.2.2.2.trans h.factor.tick.live⟩
  rw [keep.2.1]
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Scale
