import Proofs.KzgRecoverCellsAndKzgProofs.ARMSuccessExit

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Success
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.Fk20.ARM64 (Session request)
open Reconstruction (Polynomial)
open Duplicate (Core)
open Arena (VectorAt)
variable {rom : Region → Prop} {job : Session} {b : Bool}

structure History where
  prior : Reconstruction.History
  setup : Log
  computation : Log
  exit : Log

def History.length (h : History) :=
  h.prior.length + (h.setup.length + h.computation.length + h.exit.length)

def cost := 9 + Session.instructionBound + 16
def total (v : Input) := Reconstruction.total v + cost

variable {child : Option Session}

structure Plan (rom : Region → Prop) (child : Option Session)
    (c : Context) (l : Layout) (v : Input) (u : State) : Prop where
  prior : Reconstruction.Plan c l v u
  access : ∀ {hist ys s}, Reconstruction.Reach c l v u hist (some ys) s →
    ∃ job, child = some job ∧ Nonempty (Publish.Permit rom job c l v u s)
  leave : ∀ {hist ys s job xs log t}, Reconstruction.Reach c l v u hist (some ys) s →
    child = some job → ∀ a : Publish.Permit rom job c l v u s,
    Publish.Pass a xs log t → Permit c u t

inductive Journey (rom : Region → Prop) (child : Option Session)
    (c : Context) (l : Layout) (v : Input) (u : State) : History → State → Prop where
  | reject {hist s} (reject : Reconstruction.Reach c l v u hist none s) :
      Journey rom child c l v u ⟨hist,[],[],[]⟩ s
  | accept {hist ys s job xs log t tail} (prior : Reconstruction.Reach c l v u hist (some ys) s)
      (selected : child = some job) (a : Publish.Permit rom job c l v u s)
      (run : Publish.Pass a xs log t) (path : Path c t tail (finish t))
      (result : Result l v u (finish t)) :
      Journey rom child c l v u ⟨hist,xs,log,tail⟩ (finish t)

theorem Journey.result {h} (r : Journey rom child c l v u h s) :
    Rows.Rejected l v u s ∨ Result l v u s := by
  cases r with
  | reject path => exact .inl path.rejected
  | accept _ _ _ _ _ res => exact .inr res

attribute [local irreducible] Reconstruction.total Session.instructionBound

theorem Plan.paired (p : Plan rom child c l v u) (q : Plan rom child c l v w) (sp : u.sp = w.sp)
    (link : u.readReg64 .lr = w.readReg64 .lr) (lu : u.status = .Running) (lw : w.status = .Running) :
    ∃ history : History, ∃ s t,
      history.length ≤ total v ∧ Journey rom child c l v u history s ∧ Journey rom child c l v w history t := by
  obtain ⟨history,res,s,t,n,a,b⟩ := p.prior.paired q.prior sp link lu lw
  cases res with
  | none =>
    refine ⟨_,s,t,?_,.reject a,.reject b⟩
    simp only [History.length,List.length_nil,total]
    exact Nat.add_le_add n (Nat.zero_le _)
  | some ys =>
    have st : (stack u).body = (stack w).body := by simp only [stack,Stack.body,sp]
    obtain ⟨job,eq,⟨left⟩⟩ := p.access a
    obtain ⟨other,otherEq,⟨right⟩⟩ := q.access b
    have id := Option.some.inj (otherEq.symm.trans eq)
    subst other
    have top := a.complete.sp.trans (st.trans b.complete.sp.symm)
    obtain ⟨xs,log,j,f,one,two⟩ := left.pair right a.complete b.complete top
    have pa := p.leave a eq left one
    have pb := q.leave b eq right two
    have fa := one.after a.complete
    have fb := two.after b.complete
    have rightPath := pb.path fb
    rw [← pa.trace pb fa fb sp link] at rightPath
    refine ⟨_,finish j,finish f,?_,.accept a eq left one (pa.path fa) (pa.result fa),
      .accept b eq right two rightPath (pb.result fb)⟩
    simp only [History.length,total]
    exact Nat.add_le_add n (Nat.add_le_add (Nat.add_le_add one.count one.cost) (length j))

#print axioms Journey.result
#print axioms Plan.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Success
