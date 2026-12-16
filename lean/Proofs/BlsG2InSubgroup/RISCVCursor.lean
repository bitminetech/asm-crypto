import Proofs.BlsG2InSubgroup.RISCVWrapper

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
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

structure Resources.Environment (c : Resources base) extends Ambient (scopeAt c.cpu) where
  initial : Machine
  board : ScalarBoard initial
  state : StateAgrees initial c.cpu

variable {d : Resources base} {env : c.Environment} {env' : d.Environment}

abbrev History (env : c.Environment) (e : Trace) (m : Machine) (s a : CPU) :=
  Retired c.cpu env.toAmbient 0 env.initial c.cpu c.cpu e m s a

def depth (i : Nat) : Addr := if i ≤ 1 then 624#64 else 912#64

theorem adjust_sp (n : Site) (s p : Addr) (sp : s = p - depth n.val) :
    (if n.val = 1 then s - 288#64 else s) = p - BitVec.ofNat 64 (reserveSize (op n).callee) := by
  fin_cases n
  · exact sp
  · change s-288#64 = p-912#64
    change s = p-624#64 at sp
    rw [sp];bv_omega
  · exact sp

theorem depth_next : ∀ n : Site, BitVec.ofNat 64 (reserveSize (op n).callee) = depth (n.val+1) := by
  decide +kernel

structure Cursor (env : c.Environment) (i : Nat) (s : CPU) (e : Trace) : Prop where
  history : ∃ m a, History env e m s a
  stable : Stable c s
  pc : s.pc = atIndex c.cpu.pc i
  stack : s.reg 2 = c.cpu.reg 2 - depth i
  flag : s.reg 20 = c.cpu.reg 11
  untouched : Untouched c.cpu s
  saved : Saved c.cpu s
  platform : Platform c.cpu s
  bankEq : bank s = loc c.cpu
  values : Tracks (loc c.cpu) (inputPoint c.cpu) i s.mem

theorem platform (pr : Program scope entry s) (run : Replay (linkedAt entry) s e t) : Platform s t :=
  ⟨replay_platform entry s t run pr.code _ (.inl rfl),replay_platform entry s t run pr.code _ (.inr rfl)⟩

theorem Platform.trans (x : Platform s t) (y : Platform t u) : Platform s u :=
  ⟨y.1.trans x.1,y.2.trans x.2⟩

theorem initial (env : c.Environment) :
    Cursor env 0 (execute start c.cpu) (observations start c.cpu) := by
  obtain ⟨path,rights⟩ := start_run c
  obtain ⟨m,a,run⟩ := arithmetic_retire env.toAmbient 0 c.program path rights
    ⟨env.board,env.state,BorrowAgreement.refl _ _⟩
  have x := start_effect c.cpu
  have mem := x.2.2.2.2.2.1
  refine ⟨⟨m,a,run⟩,(stable c).advance run.path ?_,x.2.2.2.2.2.2,x.2.2.2.2.1,x.2.2.2.1,start_untouched _,?_,
    platform c.program path,?_,begin_tracking ?_⟩
  · intro p hp
    rw [mem]
    exact spill_outside c.frame_valid p (fun hit => hp (.inl (c.frame_inside p hit)))
  · intro p _;rw [mem]
  · simp only [bank,loc,x.1,x.2.1,x.2.2.1]
  · refine c.canonical.holds.preserve (c.layout.valid .input) ?_
    intro p hit
    rw [mem]
    exact spill_outside c.frame_valid p (fun hf => c.savedApart .input p ⟨hf,hit⟩)

structure Stage (env : c.Environment) (n : Site) (u : CPU) (e : Trace) : Prop where
  history : ∃ m a, History env e m u a
  nested : Nested c u (op n).callee
  link : u.reg 1 = atIndex c.cpu.pc (n.val+1)
  args : Args (loc c.cpu) u (op n)
  flag : u.reg 20 = c.cpu.reg 11
  untouched : Untouched c.cpu u
  saved : Saved c.cpu u
  platform : Platform c.cpu u
  bankEq : bank u = loc c.cpu
  values : Tracks (loc c.cpu) (inputPoint c.cpu) n.val u.mem

def prefixEvents (n : Site) (s : CPU) := observations (block n) s

theorem stage_of_ready (x : Cursor env n.val s e) (y : Ready c.cpu.pc n s u)
    (preserved : Untouched s u) (path : Replay (linkedAt c.cpu) s f u) (rights : Permits (scopeAt c.cpu) f) :
    Stage env n u (e ++ f) := by
  obtain ⟨m,a,h⟩ := x.history
  obtain ⟨l,b,r⟩ := arithmetic_retire env.toAmbient (0+e.length) x.stable.program path rights h.live
  have stable' := x.stable.advance r.path (by intro p _;rw [y.memory])
  have nest : Nested c u (op n).callee :=
    ⟨stable',y.pc,y.stack.trans (adjust_sp n _ _ x.stack),by rw [y.link];exact return_aligned c n⟩
  refine ⟨⟨l,b,h.append r⟩,nest,y.link,?_,y.flag.trans x.flag,x.untouched.trans preserved,?_,x.platform.trans (platform x.stable.program path),
    y.bankEq.trans x.bankEq,?_⟩
  · rw [←x.bankEq];exact y.args
  · intro p hp;rw [y.memory];exact x.saved p hp
  · rw [y.memory];exact x.values

theorem Cursor.stage (x : Cursor env n.val s e) :
    Stage env n (execute (block n) s) (e ++ prefixEvents n s) :=
  stage_of_ready x (block_effect n x.pc) (block_untouched s n) (block_run x.stable x.pc).1 (block_run x.stable x.pc).2

#print axioms Cursor.stage
#print axioms initial
end Crypto.BlsG2InSubgroup.RISCV64
