import Proofs.BlsMillerAdd.X86FillPath

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 2300000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX wrapperEvents)
open Crypto.BlsG2Add.X86_64 (layout)
open Crypto.BlsMiller.X86_64 (Path wrapper_replay branchEvent Context sumAnchor checkFragment)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
variable [FeatureProfile] {start other s t : Cpu} {a b : Authority} {l : Layout} {own : Nat}

theorem jump_checked : checkFragment true 470 sumArgs = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

def jumpEvents (s : Cpu) := wrapperEvents sumArgs s ++ [branchEvent (execute sumArgs s) (sumCall hasADX)]

theorem jump_public (pc : start.rip = other.rip) (r : Ready start a l own s 470)
    (q : Ready other b l own t 470) : jumpEvents s = jumpEvents t := by
  have pos : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  simp (config := {decide := true}) [jumpEvents,sumArgs,wrapperEvents,branchEvent,ptr,
    Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,execute,lea_reg,
    r.live,q.live,Regs.get_set_ne,pos,r.pointers.sp,q.pointers.sp]

theorem receiver (r : Ready start a l own s 470) :
    canonical (start.rip + BitVec.ofInt 64 (sumDelta hasADX)) = true := by
  have pos : 0 < Crypto.Keccak256.byteLength BlsG2Add.X86_64.selectedInstructions := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  have x := ((r.ctx.codeRights (.sum rfl .wrapper)).code 0 pos).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at x
  exact x

structure SumSite (start : Cpu) (a : Authority) (l : Layout) (own : Nat) (u : Cpu) : Prop where
  ctx : Context true start a l own u
  pc : u.rip = (sumAnchor start).rip
  live : u.ms = none
  first : (BlsG2Add.X86_64.layout u).first = l.work + 288#64
  second : (BlsG2Add.X86_64.layout u).second = l.work
  dst : (BlsG2Add.X86_64.layout u).destination = l.t
  sp : u.regs.get .rsp = l.work - 8#64
  link : u.mem.readSize .q (u.regs.get .rsp) = start.rip + 489#64

theorem jump_path (r : Ready start a (locations start) 728 s 470) :
    Path true start a s (jumpEvents s) (sumEntry hasADX s) ∧
    SumSite start a (locations start) 728 (sumEntry hasADX s) ∧
    (jumpEvents s).length = sumArgs.length + 1 := by
  obtain ⟨target,live,x,y,d,mem,_,link⟩ :=
    sum_entry hasADX start.rip s start r.live r.pointers r.pc (receiver r)
  let u := execute sumArgs s
  have prep : u.ms = none ∧ u.rip = start.rip + 484#64 ∧ u.regs.get .rsp = (locations start).work := by
    simp (config := {decide := true}) [u,execute,sumArgs,ptr,lea_reg,Regs.get_set_ne,r.live,
      r.pc,r.pointers.sp,BitVec.add_assoc]
  have grants : DataGrants a sumArgs s :=
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  obtain ⟨_,front,len,rfl⟩ := wrapper_replay jump_checked r.pc (r.ctx.code (.piece .main ()))
    (r.ctx.codeRights (.piece .main ())) grants prep.1
  have sp : (sumEntry hasADX s).regs.get .rsp = (locations start).work - 8#64 := by
    have loc := congrArg Region.base link
    change (sumEntry hasADX s).regs.get .rsp = start.regs.get .rsp - 2712#64 + 1976#64 at loc
    rw [loc]
    change _ = start.regs.get .rsp - 728#64 - 8#64
    bv_omega
  have ret : (sumEntry hasADX s).mem.readSize .q ((sumEntry hasADX s).regs.get .rsp) =
      start.rip + 489#64 := by rw [sp,mem,Crypto.X86_64.read64_write64]
  refine ⟨?_,⟨(r.ctx.pushed mem).2,target,live,x,y,d,sp,ret⟩,?_⟩
  · exact r.ctx.branch (site:=484) (disp:=BitVec.ofInt 64 (sumDelta hasADX - 489)) front
      prep.2.1 prep.2.2 prep.1 (Nat.le_of_lt heads.2.2) (by decide) (sum_decoded hasADX) rfl
  · rw [jumpEvents,List.length_append,len]; rfl

def setupEvents (s : Cpu) :=
  qEvents s ++ fillEvents (afterQ s) ++ tEvents (afterOne hasADX (afterQ s)) ++ jumpEvents (stagedState hasADX s)

def setupCount := (copyQ.length + 24 * copyCycle.length) + (fillZ hasADX).length +
  (copyT.length + 36 * copyCycle.length) + (sumArgs.length + 1)

def childState (s : Cpu) := sumEntry hasADX (stagedState hasADX s)

theorem stage_site (r : Ready start a (locations start) 728 s 297) :
    let u := childState s
    let l := locations start
    Path true start a s (setupEvents s) u ∧ SumSite start a l 728 u ∧
      Staged l (byteView s.mem) (byteView u.mem) ∧
      (∀ p, ¬l.spill.Contains p → ¬(l.bank .work).Contains p →
        (byteView u.mem).cells p = (byteView s.mem).cells p) ∧ (setupEvents s).length = setupCount := by
  obtain ⟨q,one,nq⟩ := q_path r
  obtain ⟨z,point,nz⟩ := fill_path one
  obtain ⟨p,ready,nt⟩ := t_path point
  obtain ⟨jump,site,nj⟩ := jump_path ready
  obtain ⟨data,_,_,frame⟩ := sum_prepared hasADX (base:=start.rip) (entry:=start)
    r.ctx.bounds.space.toExtents r.pointers r.live r.pc
    ((r.ctx.codeRights (.piece .main ())).code 308 heads.1).1
    ((r.ctx.codeRights (.piece .main ())).code 452 heads.2.1).1 one.pool (receiver ready)
  refine ⟨((q.append z).append p).append jump,site,data,frame,?_⟩
  unfold setupEvents stagedState
  rw [List.length_append,List.length_append,List.length_append,nq,nz,nt,nj]
  rfl

theorem setup_public (pc : start.rip = other.rip) (r : Ready start a l own s 297)
    (q : Ready other b l own t 297) : setupEvents s = setupEvents t := by
  have left := (q_path r).2.1
  have right := (q_path q).2.1
  have x := (fill_path left).2.1
  have y := (fill_path right).2.1
  unfold setupEvents stagedState
  rw [q_public pc r q,fill_public pc left right,t_public pc x y,
    jump_public pc (t_path x).2.1 (t_path y).2.1]

#print axioms jump_checked
#print axioms jump_public
#print axioms receiver
#print axioms jump_path
#print axioms stage_site
#print axioms setup_public

end Crypto.BlsMillerAdd.X86_64
