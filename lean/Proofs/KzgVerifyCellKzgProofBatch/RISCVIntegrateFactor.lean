import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateTick

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

def temp (_l : Layout) (_v : Input) (u : CPU) : Region :=
  Crypto.HMACSHA256.regionSlice (stack u).localFrame 144 32

structure Factor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : CPU) (i j : Nat) (sum coeff : Array Fr) (s : CPU) : Prop where
  tick : Tick c l v p y es u i j sum coeff s
  lt : j < 64
  rights : Grants c .product s

def mulEntry (c : Context) (s : CPU) := launch c .mul (product s)
def mulTrace (c : Context) (s : CPU) :=
  observations (code .product) s ++ trace c .mul (product s)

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
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.pc = c.base + 930#64 ∧
    t.reg 10 = (Accumulator.factor l v i j).base ∧
    t.reg 11 = (Powers.cell l v i).base ∧
    t.reg 12 = (temp l v u).base ∧
    t.reg 25 = BitVec.ofNat 64 i ∧ t.reg 26 = (Accumulator.area l v).base ∧ t.reg 27 = BitVec.ofNat 64 j := by
  obtain ⟨keep,mem,pos,left,right,out,count,idx,buf⟩ := product_effect s
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.pointers.2,?_,idx.trans h.tick.counters.1,buf.trans h.tick.counters.2,count.trans h.tick.number⟩
  · rw [pos,h.tick.pc,BitVec.add_assoc];rfl
  · rw [out,h.tick.bank.sp];rfl

theorem Factor.path :
    Path c s (observations (code .product) s) (product s) := by
  unfold product
  exact replay .product s h.tick.pc h.tick.image h.rights

theorem Factor.site : Site c .mul (product s) :=
  ⟨h.ready.2.2.1,Blocks.keep h.path h.tick.image⟩

theorem Factor.enter : Path c s (mulTrace c s) (mulEntry c s) :=
  h.path.append h.site.path

theorem Factor.paired (z : Factor c l v p y es w i j sum coeff t) (same : stack u = stack w) :
    mulTrace c s = mulTrace c t := by
  have sp := h.tick.bank.sp.trans ((congrArg Stack.body same).trans z.tick.bank.sp.symm)
  have eq := product_trace s t (h.tick.pc.trans z.tick.pc.symm) sp
  have back := h.site.paired z.site
  rw [mulTrace,mulTrace,eq,back]

#print axioms Factor.pointers
#print axioms Factor.ready
#print axioms Factor.path
#print axioms Factor.site
#print axioms Factor.enter
#print axioms Factor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
