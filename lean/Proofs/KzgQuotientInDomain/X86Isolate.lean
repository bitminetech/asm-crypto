import Proofs.KzgQuotientInDomain.X86Window

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.Linked (LinkedReplay)

theorem lift_grant {f : Stack} {r : BatchInverse.Request} {auth : Authority} {s : Cpu} {i : Instr} {ds}
    (granted : PermittedAccesses (limited f r auth) s i ds) : PermittedAccesses auth s i ds := by
  refine ⟨granted.1,?_⟩
  intro data seen p member
  have ok := granted.2 data seen p member
  cases bit : data.write <;> simp only [bit,Bool.false_eq_true,if_false,if_true,limited] at ok ⊢
  · exact ok
  · exact ⟨ok.1,ok.2.1⟩

theorem restore_family {I : Type} {fam : Crypto.X86_64.Linked.Family I}
    {f : Stack} {r : BatchInverse.Request} {auth : Authority} {s t : Cpu} {es : List Event}
    (run : LinkedReplay fam (limited f r auth) s es t) : LinkedReplay fam auth s es t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (lift_grant grants) ih

theorem restore_batch {f : Stack} {r : BatchInverse.Request} {auth : Authority}
    {s t : Cpu} {es : List Event} {adx : Bool} {base : Val}
    (run : BatchInverse.X86_64.Walk adx base (limited f r auth) s es t) :
    BatchInverse.X86_64.Walk adx base auth s es t := by
  induction run with
  | main p => exact .main (restore_family p)
  | header p => exact .header (restore_family p)
  | child p =>
    apply BatchInverse.X86_64.Walk.child
    induction p with
    | nil => exact .nil _
    | step live fetched form grants _ ih => exact .step live fetched form (lift_grant grants) ih
  | append _ _ x y => exact .append x y

variable {d e : BatchInverse.X86_64.Context} {s : Cpu} {es : List (Event)}

structure BatchRun (d : BatchInverse.X86_64.Context) (out : Cpu) (es : List (Event)) : Prop where
  path : d.Path d.entry es out
  result : BatchInverse.X86_64.Result d.entry out
  stable : BatchInverse.Unchanged d.req d.frame (view d.entry) (view out)

theorem unmask (path : (masked d).Path (masked d).entry es s)
    (res : BatchInverse.X86_64.Result (masked d).entry s) : ∃ t, BatchRun d t es := by
  refine ⟨s,restore_batch path,res,?_⟩
  intro p area output
  have eq := path.keeps_unwritable p (fun h => h.2.elim area output)
  unfold view byteView Arm64.Memory.ofFn
  simp only [show (masked d).entry = d.entry from rfl] at eq
  simp only [eq]

theorem mask_inputs (d : BatchInverse.X86_64.Context) :
    (masked d).req.inputs (view (masked d).entry) = d.req.inputs (view d.entry) := rfl

theorem isolated_pair (same : BatchInverse.X86_64.Public d e)
    (left : BatchInverse.X86_64.Resources (masked d)) (right : BatchInverse.X86_64.Resources (masked e))
    (data : d.req.inputs (view d.entry) = e.req.inputs (view e.entry)) :
    ∃ u v es, BatchRun d u es ∧ BatchRun e v es ∧ es.length ≤ BatchInverse.X86_64.instructionBound d.req := by
  have publicArgs : BatchInverse.X86_64.Public (masked d) (masked e) :=
    ⟨same.base,same.stack,same.req,same.adx⟩
  obtain ⟨u,v,ev,a,b,len,x,y⟩ := BatchInverse.X86_64.local_pair publicArgs left right
    ((mask_inputs d).trans (data.trans (mask_inputs e).symm))
  obtain ⟨i,j⟩ := unmask a x
  obtain ⟨k,l⟩ := unmask b y
  exact ⟨i,k,ev,j,l,len⟩

end Crypto.Kzg.QuotientInDomain.X86_64
