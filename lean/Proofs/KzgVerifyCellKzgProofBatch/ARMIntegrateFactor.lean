import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateTick

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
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
variable {j : Nat} {sum coeff : Array Fr}

def temp (l : Layout) (v : Input) (_u : State) : Region :=
  Accumulator.temporary l v

structure Factor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : State) (i j : Nat) (sum coeff : Array Fr) (s : State) : Prop where
  tick : Tick c l v p y es u i j sum coeff s
  lt : j < 64
  read : ProductRead s

def mulEntry (c : Context) (s : State) := launch c .mul (product s)
def mulTrace (c : Context) (s : State) :=
  decodedEvents (code .product) s ++ trace c .mul (product s)

variable (h : Factor c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] product

theorem Factor.pointers :
    coefficient s = (Accumulator.factor l v i j).base ∧ powerArg s = (Powers.cell l v i).base := by
  have pw : s.mem.read64 ((stack u).body + 40#64) = (Columns.area l v 5).base :=
    h.tick.bank.columns 5
  rw [coefficient,powerArg,h.tick.number,h.tick.counters.1,h.tick.bank.sp,h.tick.pointer,pw,
    ← Powers.base,Powers.shifted]
  exact ⟨Accumulator.slot_base _ _,rfl⟩

theorem Factor.ready :
    let t := product s
    Arrays.Keep s t ∧ t.mem = s.mem.write64 ((stack u).body + 96#64) (BitVec.ofNat 64 j) ∧
    t.pc = c.base + 1192#64 ∧
    t.readReg64 .x0 = (Accumulator.factor l v i j).base ∧
    t.readReg64 .x1 = (Powers.cell l v i).base ∧
    t.readReg64 .x2 = (temp l v u).base ∧
    t.readReg64 .x27 = BitVec.ofNat 64 i ∧ t.readReg64 .x28 = (Accumulator.area l v).base := by
  obtain ⟨keep,mem,pos,left,right,out,idx,buf⟩ := product_effect s h.read
  rw [h.tick.bank.sp,h.tick.number] at mem
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.pointers.2,?_,idx.trans h.tick.counters.1,buf.trans h.tick.counters.2⟩
  · rw [pos,h.tick.pc,BitVec.add_assoc];rfl
  · rw [out,h.tick.counters.2,Accumulator.base]
    change _ = l.work + 262184#64
    bv_omega

theorem Factor.path :
    Path c s (decodedEvents (code .product) s) (product s) := by
  have live := h.ready.1.2.2.2.2.2.2.2.2.2.trans h.tick.live
  unfold product at live ⊢
  exact replay .product s h.tick.pc h.tick.image live

theorem Factor.site : Site c .mul (product s) :=
  ⟨h.ready.2.2.1,Blocks.keep h.path h.tick.image,h.ready.1.2.2.2.2.2.2.2.2.2.trans h.tick.live⟩

theorem Factor.enter : Path c s (mulTrace c s) (mulEntry c s) :=
  h.path.append h.site.path

theorem Factor.paired (z : Factor c l v p y es w i j sum coeff t) (same : stack u = stack w) :
    mulTrace c s = mulTrace c t := by
  have sp := h.tick.bank.sp.trans ((congrArg Stack.body same).trans z.tick.bank.sp.symm)
  have eq := product_trace s t h.read z.read (h.tick.pc.trans z.tick.pc.symm) sp
  have back := h.site.paired z.site (h.ready.1.1.trans (sp.trans z.ready.1.1.symm))
  rw [mulTrace,mulTrace,eq,back]

#print axioms Factor.pointers
#print axioms Factor.ready
#print axioms Factor.path
#print axioms Factor.site
#print axioms Factor.enter
#print axioms Factor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
