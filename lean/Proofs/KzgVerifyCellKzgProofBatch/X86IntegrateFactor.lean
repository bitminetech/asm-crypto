import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateTick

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

def temp (_l : Layout) (_v : Input) (u : Cpu) : Region :=
  Crypto.HMACSHA256.regionSlice (stack u).localFrame 160 32

structure Factor (c : Context) (l : Layout) (v : Input) (p : Prefix) (y : Values)
    (es : Array CosetEvals) (u : Cpu) (i j : Nat) (sum coeff : Array Fr) (s : Cpu) : Prop where
  tick : Tick c l v p y es u i j sum coeff s
  lt : j < 64
  rights : Grants c .product s
  target : canonical (CellRoutine.target (call c.adx .mul) c.base) = true
  push : PermittedAccesses c.auth (product s) (Calls.call (call c.adx .mul)) (Calls.callPush (product s))

def mulEntry (c : Context) (s : Cpu) := launch c .mul (product s)
def mulTrace (c : Context) (s : Cpu) :=
  Native.eventsFor (code .product) s ++ trace c .mul (product s)

variable (h : Factor c l v p y es u i j sum coeff s)
include h
attribute [local irreducible] product

theorem Factor.pointers :
    coefficient s = (Accumulator.factor l v i j).base ∧ powerArg s = (Powers.cell l v i).base := by
  have pw : (byteView s.mem).read64 ((stack u).body + 40#64) = (Columns.area l v 5).base :=
    h.tick.bank.columns 5
  have number : Rows.index s = BitVec.ofNat 64 i := by rw [← h.tick.idx]; simp
  change s.mem.readSize .q (s.regs.get .rsp + 104#64) = BitVec.ofNat 64 i at number
  rw [coefficient,powerArg,h.tick.number,number,h.tick.bank.sp,byteView_read64,byteView_read64,
    h.tick.pointer,pw,← Powers.base,Powers.shifted]
  exact ⟨Accumulator.slot_base _ _,rfl⟩

theorem Factor.ready :
    let t := product s
    Arrays.Keep s t ∧ t.mem = s.mem ∧
    t.rip = c.base + 1430#64 ∧
    t.regs.get .rdi = (Accumulator.factor l v i j).base ∧
    t.regs.get .rsi = (Powers.cell l v i).base ∧
    t.regs.get .rdx = (temp l v u).base := by
  obtain ⟨keep,mem,pos,left,right,out⟩ := product_effect s h.tick.live
  refine ⟨keep,mem,?_,left.trans h.pointers.1,right.trans h.pointers.2,?_⟩
  · rw [pos,h.tick.pc,BitVec.add_assoc];rfl
  · rw [out,h.tick.bank.sp];rfl

theorem Factor.path :
    Path c s (Native.eventsFor (code .product) s) (product s) := by
  unfold product
  exact replay .product s h.tick.pc h.tick.image h.rights

theorem Factor.site : Site c .mul (product s) :=
  ⟨h.ready.2.2.1,h.path.keeps_code c.text h.tick.image,h.ready.1.2.2.2.2.2.2.2.trans h.tick.live,h.target,h.push⟩

theorem Factor.enter : Path c s (mulTrace c s) (mulEntry c s) :=
  h.path.append h.site.path

theorem Factor.paired (z : Factor c l v p y es w i j sum coeff t) (same : stack u = stack w) :
    mulTrace c s = mulTrace c t := by
  have sp := h.tick.bank.sp.trans ((congrArg Stack.body same).trans z.tick.bank.sp.symm)
  have eq := product_trace s t h.tick.live z.tick.live (h.tick.pc.trans z.tick.pc.symm) sp
  have back := h.site.paired z.site (h.ready.1.1.trans (sp.trans z.ready.1.1.symm))
  rw [mulTrace,mulTrace,eq,back]

#print axioms Factor.pointers
#print axioms Factor.ready
#print axioms Factor.path
#print axioms Factor.site
#print axioms Factor.enter
#print axioms Factor.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
