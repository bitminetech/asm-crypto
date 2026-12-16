import Proofs.BlsClearCofactor.RISCVNext

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_exec)
open Crypto.BlsG2Mul.Standard.RISCV64 (clipped_loaded)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.Linked (fragment_replay checkFragment)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {c : Resources base} {i : Nat} {n : Site}

variable {d : Resources base} {env : c.Environment} {env' : d.Environment}

open Crypto.BlsG2Mul.Standard.RISCV64 (observations_count)

theorem advance (x : Cursor env n.val s e) (y : Cursor env' n.val t e)
    (len : e.length ≤ budget n.val) (same : Same c.cpu d.cpu) :
    ∃ l r g, g.length ≤ budget (n.val+1) ∧ Cursor env (n.val+1) l g ∧ Cursor env' (n.val+1) r g := by
  have left := x.stage (n := n)
  have right := y.stage (n := n)
  have pre : prefixEvents n s = prefixEvents n t :=
    block_public n (by rw [x.pc,y.pc,same.pc])
  rw [←pre] at right
  obtain ⟨_,_,p⟩ := left.history
  obtain ⟨_,_,q⟩ := right.history
  obtain ⟨g,steps,lp,rp⟩ := paired (left.start p) (right.start q) same.pc
    (request left.nested left.args left.values)
    (request right.nested right.args right.values) (left.public right same)
  obtain ⟨l,r1⟩ := left.next p lp
  obtain ⟨r,r2⟩ := right.next q rp
  refine ⟨l,r,_,?_,r1,r2⟩
  rw [budget_succ,List.length_append,List.length_append,prefixEvents,observations_count]
  exact Nat.add_le_add (Nat.add_le_add_right len _) steps

theorem run (env : c.Environment) (env' : d.Environment) (same : Same c.cpu d.cpu)
    (i : Nat) (ok : i ≤ 12) :
    ∃ l r g, g.length ≤ budget i ∧ Cursor env i l g ∧ Cursor env' i r g := by
  induction i with
  | zero =>
    have y := initial env'
    rw [←start_public same.pc same.stack] at y
    refine ⟨_,_,_,?_,initial env,y⟩
    rw [observations_count]
    exact Nat.le_refl _
  | succ i ih =>
    obtain ⟨_,_,_,len,x,y⟩ := ih (by omega)
    exact advance (n := ⟨i,ok⟩) x y len same

structure Complete (env : c.Environment) (s : CPU) (e : Trace) : Prop where
  history : ∃ m a, History env e m s a
  value : Holds s.mem (loc c.cpu .result) (reference (inputPoint c.cpu))
  caller : Returned c.cpu s
  platform : Platform c.cpu s
  frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem complete (x : Cursor env 12 s e) :
    Complete env (execute finish s) (e ++ observations finish s) := by
  obtain ⟨m,a,h⟩ := x.history
  obtain ⟨path,rights⟩ := finish_run x.stable x.pc x.stack
  obtain ⟨_,_,r⟩ := arithmetic_retire env.toAmbient (0+e.length) x.stable.program path rights h.live
  have mem := (finish_effect s).1
  refine ⟨⟨_,_,h.append r⟩,?_,release x.saved c.frame_valid x.stack c.returnAligned,
    x.platform.trans (platform x.stable.program path),?_⟩
  · rw [mem];exact x.values.final
  · rw [mem];exact x.stable.outside

theorem native_pair (env : c.Environment) (env' : d.Environment) (same : Same c.cpu d.cpu) :
    ∃ l r e, e.length ≤ stepsBound ∧ Complete env l e ∧ Complete env' r e := by
  obtain ⟨s,t,e,steps,x,y⟩ := run env env' same 12 (by decide)
  have done := complete y
  have pc : s.pc = t.pc := by rw [x.pc,y.pc,same.pc]
  have sp : s.reg 2 = t.reg 2 := by rw [x.stack,y.stack,same.frame_eq]
  rw [←finish_public pc sp] at done
  refine ⟨_,_,_,?_,complete x,done⟩
  rw [stepsBound,List.length_append,observations_count]
  exact Nat.add_le_add_right steps _

#print axioms native_pair
end Crypto.BlsClearCofactor.RISCV64
