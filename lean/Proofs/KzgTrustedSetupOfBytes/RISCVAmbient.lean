import Proofs.KzgTrustedSetupOfBytes.RISCVSerial
import Proofs.KzgTrustedSetupOfBytes.RISCVCode
import Proofs.BlsHashToG2Point.RISCVRecover
import Proofs.BlsG2Decode.RISCVCalls
import Proofs.BlsClearCofactor.RISCVProgram

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient Live extend Retirement)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (TextImage Stable)
open Crypto.BlsG1Decode.RISCV64 (NativeRun)
open Crypto.BlsHashToG2Point.RISCV64.Stages (recover)
open Crypto.BlsG2Decode.RISCV64 (Tracked track_parser)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {s t u a b : CPU} {sc : BorrowScope} {base : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

structure Grants (sc : BorrowScope) (base : Addr) (s : CPU) : Prop where
  permissions : ScopedPermissions sc s.mem
  assigned : ∀ p perm, s.mem.perm p = some perm →
    sc.protected p ∧ (perm.w = true → sc.exclusive p)
  image : TextImage riscvInstructions base s

theorem Grants.keep (g : Grants sc base s) (st : Stable s t) : Grants sc base t :=
  ⟨g.permissions.preserved (congrFun st.permissions),fun p flag h =>
    g.assigned p flag (by rw [← st.permissions];exact h),g.image.advance st⟩

theorem Grants.identity (g : Grants sc base s) : view sc s = s := by
  classical
  have mem : restrictMem sc s.mem = s.mem := by
    ext p
    cases h : s.mem.cells p with
    | none => simp [restrictMem,h]
    | some item =>
      obtain ⟨perm,byte⟩ := item
      cases perm with
      | none => simp [restrictMem,h,restrictPerm]
      | some flags =>
        have at_p : s.mem.perm p = some flags.rwx := by simp [Arm64.Memory.perm,h]
        obtain ⟨held,own⟩ := g.assigned _ _ at_p
        have mask : (flags.w && decide (sc.exclusive p)) = flags.w := by
          cases eq : flags.w
          · rfl
          · simp [own eq]
        simp [restrictMem,h,restrictPerm,held,mask]
  rw [view,mem]
  rfl

theorem wrapper_walk (run : Replay base s e t) (image : TextImage riscvInstructions base s) :
    BlsG2Uncompress.RISCV64.Walk s e t := by
  refine .scalar (base := base) image wrapper_sail ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih



structure Realized (ctx : Ambient sc) (s : CPU) (e : Trace) (t : CPU) : Prop where
  run : ∀ (tick : Nat) {m : Machine} {a : CPU}, Live sc m s a →
    ∃ n b, Retirement ctx.schedule tick m a e n b ∧ Live sc n t b ∧
      SystemRegistersAgree m n ∧ Permits sc e

theorem Realized.append (p : Realized ctx s e t) (q : Realized ctx t f u) :
    Realized ctx s (e ++ f) u := by
  constructor
  intro tick m a now
  obtain ⟨n,b,first,next,sys,held⟩ := p.run tick now
  obtain ⟨last,d,second,finish,fixed,other⟩ := q.run (tick+e.length) next
  exact ⟨last,d,first.append second,finish,sys.trans fixed,
    fun row hr => (List.mem_append.mp hr).elim (held row) (other row)⟩

theorem Realized.wrapper (path : BlsG2Uncompress.RISCV64.Walk s e t)
    (p : Grants sc base s) : Realized ctx s e t := by
  constructor
  intro tick m a live
  obtain ⟨raw,n,b,eq,frame,way,state,sys,agree⟩ :=
    path.retire (env := ctx.schedule) ctx.ram tick p.identity.symm live.agree live.board live.state
  have outside (q : Addr) (away : ¬sc.exclusive q) : t.mem.cells q = s.mem.cells q :=
    path.stable.readonly_cell q (Bool.eq_false_iff.mpr fun w => away (p.permissions.write q w))
  have seen := (p.keep path.stable).identity.trans eq
  have same := recover seen outside frame
  subst raw
  exact ⟨n,b,(track_parser way).retirement,⟨live.board.of_system sys,state,agree⟩,sys,path.borrowed p.permissions⟩

theorem track {P : Addr → Prop} {env : MemorySchedule P}
    (run : NativeRun env tick m s e n t) : Tracked env tick m s e n t := by
  induction run with
  | nil => exact .nil ..
  | segment check path _ ih => exact .append (.ops check path) ih

theorem Realized.first (p : G1.ParseRun base s e t)
    (inc : Included (BlsG1Uncompress.RISCV64.scope base s) sc) : Realized ctx s e t := by
  constructor
  intro tick m a now
  have placement := BlsG1Uncompress.RISCV64.caller_sail_placement p.image
    (fun q h => ctx.ram q (inc.protectedAt q h))
  obtain ⟨n,b,way,state,sys,agree⟩ :=
    p.run.retire (env := ctx.restrict inc) (BlsG1Uncompress.RISCV64.caller_images p.image)
      placement p.owned tick (inc.restrict now.agree) now.board now.state
  have path : Tracked ctx.schedule tick m a e n b :=
    track (NativeRun.of_parser (incl := inc.protectedAt) way)
  exact ⟨n,b,path.retirement,⟨now.board.of_system sys,state,
    extend now.agree agree p.frame (path.local_frame p.owned)⟩,sys,inc.permissions p.owned⟩

theorem Realized.second (p : G2.ParseRun base s e t)
    (inc : Included (BlsG2Uncompress.RISCV64.scope base s) sc) : Realized ctx s e t := by
  constructor
  intro tick m a now
  have rights : Permits (BlsG2Uncompress.RISCV64.scope base s) e :=
    p.run.borrowed (BlsFp6Mul.RISCV64.restricted_scope _ _)
  obtain ⟨raw,n,b,seen,frame,run,state,sys,agree⟩ :=
    p.run.retire (env := ctx.restrict inc) (fun q h => ctx.ram q (inc.protectedAt q h))
      tick rfl (inc.restrict now.agree) now.board now.state
  have eq := recover seen p.frame frame
  subst raw
  have path : Tracked ctx.schedule tick m a e n b := (track_parser run).adapt rfl
  exact ⟨n,b,path.retirement,⟨now.board.of_system sys,state,
    extend now.agree agree p.frame (path.local_frame rights)⟩,sys,inc.permissions rights⟩

theorem Journey.realize (path : Journey base sc s e t) (g : Grants sc base s) :
    Realized ctx s e t ∧ Grants sc base t := by
  induction path with
  | wrapper r =>
    have h := wrapper_walk r g.image
    exact ⟨.wrapper h g,g.keep h.stable⟩
  | first _ _ inc r => exact ⟨.first r inc,g.keep r.stable⟩
  | second _ _ inc r => exact ⟨.second r inc,g.keep r.stable⟩
  | append _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih g
    obtain ⟨y,hy⟩ := jh hx
    exact ⟨x.append y,hy⟩

#print axioms Grants.keep
#print axioms Grants.identity
#print axioms wrapper_walk
#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms track
#print axioms Realized.first
#print axioms Realized.second
#print axioms Journey.realize

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
