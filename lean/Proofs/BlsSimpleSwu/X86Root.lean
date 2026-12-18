import Proofs.BlsSimpleSwu.X86RootRoom

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp2Sqrt.X86_64 (SqrtBuild Resources clipped accepted family instructionBound)
open Crypto.BlsG2Uncompress.X86_64 (rootInput root_input_eq RootRoom RootCall root_pair)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def rootSite (second : Bool) : CallSite := if second then .rootTwo else .rootOne

structure RootReady (base : Val) (origin current : Cpu) (second : Bool) : Prop extends
    LocalState base origin current (rootSite second).start where
  canonical : BlsFp6Mul.reduced (value origin current (.work 4))

def rootResult (origin current : Cpu) :=
  squareRoot (value origin current (.work 4))

structure Rooted (base : Val) (origin before current : Cpu) (second : Bool) : Prop extends
    LocalState base origin current ((rootSite second).offset + 5) where
  other : ∀ a, Operand.work 6 ≠ a → value origin current a = value origin before a
  root : ∀ y, rootResult origin before = some y → value origin current (.work 6) = y
  status : current.regs.get .rax = if (rootResult origin before).isSome then 0#64 else 10#64


variable {second : Bool}

theorem AtChild.root_source (h : AtChild fast base (rootSite second) a s t) :
    t.regs.get .rdi = (Operand.work 4).addr (layout a) := by
  rw [h.step.first]; cases second <;> simp only [rootSite,Bool.false_eq_true,if_false,if_true,CallSite.first,h.before.stack] <;> rfl

theorem AtChild.root_target (h : AtChild fast base (rootSite second) a s t) :
    t.regs.get .rsi = (Operand.work 6).addr (layout a) := by
  rw [h.step.second]; cases second <;> simp only [rootSite,Bool.false_eq_true,if_false,if_true,CallSite.second,h.before.stack] <;> rfl

theorem AtChild.root_input (h : AtChild fast base (rootSite second) a s t) (g : Geometry a) :
    rootInput t = element (value a s (.work 4)) := by
  rw [rootInput,h.root_source,h.read g]
  exact BlsG2Uncompress.bytes_of_values rfl

variable [build : SqrtBuild]

theorem Invoke.root_resources (h : Invoke build.adx base (rootSite second) ra a s ev t)
    (room : RootRoom ((rootSite second).target build.adx base) ra (slots build.adx base (rootSite second) a))
    (g : Geometry a) (p : RootReady base a s second) :
    ∃ c : Resources ((rootSite second).target build.adx base), c.authority = ra ∧ c.cpu = t := by
  apply root_enter room h.child.args h.child.step.live h.kept h.link
  rw [h.child.root_source,h.child.read g]
  exact p.canonical

theorem root_done {e : List Event} (g : Geometry a) (p : RootReady base a s second)
    (h : Invoke build.adx base (rootSite second) ra a s ev t)
    (call : RootCall ((rootSite second).target build.adx base) ra t e u) :
    Path build.adx base ra s (ev ++ e) u ∧ Rooted base a s u second := by
  have part : Piece build.adx base (family ((rootSite second).target build.adx base)) := by
    cases second <;> exact .root
  have keep (q : Val) (away : ¬(layout a).child.Contains q)
      (other : ¬((Operand.work 6).region (layout a)).Contains q) : u.mem.read q = t.mem.read q := by
    apply call.outside
    rintro (spill | dst)
    · exact away (h.child.spill g 1264 (by decide) spill)
    · apply other
      rw [Operand.area]
      change (Region.mk (t.regs.get .rsi) 96).Contains q at dst
      rw [h.child.root_target] at dst
      exact dst
  refine ⟨(Path.wrapper h.path).append (.linked part call.path),
    p.toLocalState.advance g h.child call.frame
      (fun q away other => keep q away (fun hit => other (work_inside g.layout_valid 6 hit))), ?_, ?_, ?_⟩
  · intro op ne
    apply preserves_read g.layout_valid ne
    intro q away other
    simp only [byteView, Arm64.Memory.ofFn, keep q away other,h.child.outside g q away]
  · intro y success
    have res := call.value y (by rw [h.child.root_input g]; exact success)
    rw [h.child.root_target] at res
    apply values_from_bytes _ res
    unfold rootResult squareRoot BlsFp2Sqrt.reference at success
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp success
    exact encoded_reduced x
  · have st := call.status
    rw [h.child.root_input g] at st
    exact st

theorem paired_root (ga : Gate build.adx base ra a) (gb : Gate build.adx base rb b) (same : SamePublic a b)
    (left : RootRoom ((rootSite second).target build.adx base) ra (slots build.adx base (rootSite second) a))
    (right : RootRoom ((rootSite second).target build.adx base) rb (slots build.adx base (rootSite second) b))
    (ha : RootReady base a s second) (hb : RootReady base b t second)
    (eq : value a s (.work 4) = value b t (.work 4)) :
    ∃ events outA outB, events.length ≤ 4 + instructionBound ∧
      Path build.adx base ra s events outA ∧ Path build.adx base rb t events outB ∧
      Rooted base a s outA second ∧ Rooted base b t outB second := by
  obtain ⟨front,u,v,len,h,k⟩ := paired_invoke ha.toLocalState hb.toLocalState ga gb same
  obtain ⟨c,rfl,rfl⟩ := h.root_resources left ga.geometry ha
  obtain ⟨d,rfl,rfl⟩ := k.root_resources right gb.geometry hb
  have pub : BlsFp2Sqrt.X86_64.SamePublic (clipped c) (clipped d) := by
    refine ⟨?_,?_,?_,h.child.step.link.trans k.child.step.link.symm,?_⟩
    · change c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
      rw [h.child.root_source,k.child.root_source,same.layout_eq]
    · change c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
      rw [h.child.root_target,k.child.root_target,same.layout_eq]
    · change c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
      rw [h.child.stack,k.child.stack,same.work]
    · change accepted c.cpu = accepted d.cpu
      rw [accepted,accepted,root_input_eq,root_input_eq,h.child.root_input ga.geometry,
        k.child.root_input gb.geometry,eq]
  obtain ⟨trail,m,n,count,l,r⟩ := root_pair c d pub
  obtain ⟨pa,sa⟩ := root_done ga.geometry ha h l
  obtain ⟨pb,sb⟩ := root_done gb.geometry hb k r
  refine ⟨_,_,_,?_,pa,pb,sa,sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len count

#print axioms AtChild.root_source
#print axioms AtChild.root_target
#print axioms AtChild.root_input
#print axioms Invoke.root_resources
#print axioms root_done
#print axioms paired_root

end Crypto.BlsSimpleSwu.X86_64
