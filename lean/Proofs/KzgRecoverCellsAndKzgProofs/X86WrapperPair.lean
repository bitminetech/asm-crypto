import Proofs.KzgRecoverCellsAndKzgProofs.X86SitePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {ctx : Context} {child : Extension ctx} {s t u w z : Cpu} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}

open Crypto.Kzg.Fk20.X86_64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X86_64 (byteView)
open Crypto.Baseline (KeepsBorrowed)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : Cpu}

attribute [local irreducible] launch
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsClearCofactor.X86_64 (Permits)
variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log}

structure Plan (ctx : Context) (rom : Region → Prop) (next : Option Session)
    (l : Layout) (v : Input) (u : Cpu) : Prop where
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
    (sp : u.regs.get .rsp = w.regs.get .rsp)
    (d : Driver ctx u) (e : Driver ctx w) :
    ∃ xs r z, List.length xs ≤ Success.total v ∧
      Complete d rom next l v xs r ∧ Complete e rom next l v xs z := by
  obtain ⟨hist,res,s,t,len,one,two⟩ := p.prior.paired q.prior sp
  have va := restore p.bindings.access one
  have vb := restore q.bindings.access two
  have count := hist.count.le.trans len
  cases res with
  | none =>
    obtain ⟨_,h⟩ := front d va
    obtain ⟨_,g⟩ := front e vb
    exact ⟨_,_,_,count.trans (Nat.le_add_right _ _),
      h.reject p.owned one.rejected,g.reject q.owned two.rejected⟩
  | some ys =>
    obtain ⟨job,eq,a,west⟩ := p.fk.access one
    obtain ⟨job',eq',b,east⟩ := q.fk.access two
    have id := Option.some.inj (eq'.symm.trans eq)
    subst job'
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    have top := one.complete.sp.trans (st.trans two.complete.sp.symm)
    obtain ⟨setup,pa,pb,bound⟩ := a.ready.paired b.ready top
    obtain ⟨_,ha⟩ := front d (va.append (.wrapper va.next pa))
    obtain ⟨_,hb⟩ := front e (vb.append (.wrapper vb.next pb))
    obtain ⟨log,tail,r,z,cost,last,left,right⟩ := west.paired east eq p.owned q.owned
      p.bindings.rights.perm sp one.complete two.complete ha hb
    refine ⟨_,r,z,?_,left,right⟩
    simp only [List.length_append]
    exact budget v count bound cost last

#print axioms budget
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
