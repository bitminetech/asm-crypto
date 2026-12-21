import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSitePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.RISCV64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : CPU}

attribute [local irreducible] launch
open Crypto.BlsXmd.RISCV64 (Plain)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)
variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log} {m n k : Machine}

structure Plan (ctx : Context) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (u : CPU) : Prop where
  prior : Reconstruction.Plan ctx.place l v u
  bindings : Bindings ctx l v u
  owned : Owned ctx l v u
  fk : Resources ctx rom next l v u

attribute [local irreducible] Session.instructionBound Reconstruction.total

theorem budget (v : Input) {i j k r : Nat} (history : i ≤ Reconstruction.total v)
    (setup : j ≤ 9) (job : k ≤ Session.instructionBound) (finish : r ≤ 16) :
    i + j + k + r ≤ Success.total v := by
  rw [Nat.add_assoc i j,Nat.add_assoc i]
  exact Nat.add_le_add history (Nat.add_le_add (Nat.add_le_add setup job) finish)

theorem Plan.paired (p : Plan ctx rom next l v u) (q : Plan ctx rom next l v w)
    (sp : u.reg 2 = w.reg 2)
    (d : Driver ctx u) (e : Driver ctx w) :
    ∃ xs r z, List.length xs ≤ Success.total v ∧
      Complete d rom next l v xs r ∧ Complete e rom next l v xs z := by
  obtain ⟨hist,res,s,t,len,one,two,_,_,_,_,va,vb⟩ :=
    restore p.prior q.prior p.bindings.access q.bindings.access sp d.env e.env 0
      (m := d.machine) (n := e.machine) (x := u) (y := w)
      ⟨d.board,d.initial,.refl _ _⟩ ⟨e.board,e.initial,.refl _ _⟩
  have count := hist.count.le.trans len
  cases res with
  | none =>
    have h := front (d := d) va
    have g := front (d := e) vb
    exact ⟨_,_,_,count.trans (Nat.le_add_right _ _),
      h.reject p.owned one.rejected,g.reject q.owned two.rejected⟩
  | some ys =>
    obtain ⟨job,eq,a,west⟩ := p.fk.access one
    obtain ⟨job',eq',b,east⟩ := q.fk.access two
    have id := Option.some.inj (eq'.symm.trans eq)
    subst job'
    obtain ⟨setup,pa,pb,bound⟩ := a.ready.paired b.ready
    obtain ⟨ml,xl,aa⟩ := va.follow (.wrapper va.rights pa)
    obtain ⟨mr,xr,bb⟩ := vb.follow (.wrapper vb.rights pb)
    have ha : Front d (hist.events ++ setup) (launch ctx.place s) xl ml := by
      apply front
      simpa only [nativeEvents,List.map_append] using aa
    have hb : Front e (hist.events ++ setup) (launch ctx.place t) xr mr := by
      apply front
      simpa only [nativeEvents,List.map_append] using bb
    obtain ⟨log,tail,r,z,cost,last,left,right⟩ := west.paired east eq p.owned q.owned
      sp one.complete two.complete ha hb
    refine ⟨_,r,z,?_,left,right⟩
    simp only [List.length_append]
    exact budget v count bound cost last

#print axioms budget
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
