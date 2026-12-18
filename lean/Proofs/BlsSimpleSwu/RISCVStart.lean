import Proofs.BlsSimpleSwu.RISCVContext

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Poly1305.RISCV64 (savedOffset)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.ARM64.Imported (caller_outside_delta)

variable {s t : CPU} {base : Addr} {events : List (List Access)} {c : Invocation base} {off : Nat}

theorem Replay.permissions (path : Replay base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | @step s t op events fetched grants tail ih => exact ih.trans (op.permissions s p)

theorem Replay.read (path : Replay base s events t) (p : Addr) (n : Nat)
    (allowed : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.keeps_read _ _ _ allowed)

theorem Replay.keeps_shared (path : Replay base s events t) (ctx : Context c.cpu s)
    (p : Addr) (hit : (scope c.cpu).shared p) : t.mem.cells p = s.mem.cells p := by
  have noWrite : ((s.mem.perm p).w && !(s.mem.perm p).x) = false :=
    Bool.eq_false_iff.mpr (fun bad => c.separated p (ctx.grants.write p bad) hit)
  clear ctx
  induction path with
  | nil => rfl
  | @step s t op events fetched grants tail ih =>
    exact (ih (by rw [op.permissions]; exact noWrite)).trans (op.protected_cell s p grants noWrite)

theorem Replay.context (path : Replay base s events t) (ctx : Context c.cpu s) : Context c.cpu t :=
  ⟨fun p => (path.permissions p).trans (ctx.permissions p),
    fun p n allowed => path.read p n (ctx.read p n allowed),
    fun p hit => (path.keeps_shared (c := c) ctx p hit).trans (ctx.shared p hit)⟩

theorem save_region (s : CPU) : saveArea s = ⟨s.reg 2#5 - 112#64, 104⟩ := by
  rw [saveArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

def captured (s : CPU) := execute capture s

theorem capture_state (c : Invocation base) :
    LocalState base c.cpu (captured c.cpu) 68 := by
  have run := capture_linked _ c.pc (wrapper_loaded c) (wrapper_grants c.toResources)
    (caller_save_grants c.toResources)
  have h := capture_effect c.cpu
  refine ⟨⟨h.pc.trans (by rw [c.pc]), h.stack, h.output, h.input, h.table⟩,
    run.context (c := c) (initial_context _), fun _ _ => rfl, ?_⟩
  intro p away
  rw [captured, h.memory]
  apply writeWords_outside
  have outside : ¬(saveArea c.cpu).Contains p := fun hit =>
    away (local_inside c.toResources 2432 104 (by decide) hit)
  have gap := caller_outside_delta _ (local_valid c.toResources 2432 104 (by decide)) p outside
  change (saveArea c.cpu).bytes ≤ (p - (saveArea c.cpu).base).toNat at gap
  rw [save_region] at gap
  exact gap

theorem start_pair (a b : Invocation base) (stack : a.cpu.reg 2 = b.cpu.reg 2) :
    ∃ events, events.length = 18 ∧ Replay base a.cpu events (captured a.cpu) ∧
      Replay base b.cpu events (captured b.cpu) ∧ LocalState base a.cpu (captured a.cpu) 68 ∧
        LocalState base b.cpu (captured b.cpu) 68 := by
  obtain ⟨ev,len,x,y⟩ := capture_paired _ _ a.pc b.pc stack (wrapper_loaded a) (wrapper_loaded b)
    (wrapper_grants a.toResources) (wrapper_grants b.toResources)
    (caller_save_grants a.toResources) (caller_save_grants b.toResources)
  exact ⟨ev,len,x,y,capture_state a,capture_state b⟩

theorem scan_reads (h : LocalState base c.cpu s off) : ScanReads s := by
  intro i fit
  rw [h.cursor.stack, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply h.context.access
  apply work_read c.toResources
  · omega
  · omega

theorem sign_reads (ctx : Context c.cpu s) (sp : s.reg 2#5 = workingStack c.cpu) : SignReads s := by
  unfold SignReads
  rw [sp]
  exact ⟨ctx.access _ (work_read c.toResources 864 (by decide) (by decide)),
    ctx.access _ (work_read c.toResources 872 (by decide) (by decide))⟩

theorem restore_reads (ctx : Context c.cpu s) (sp : s.reg 2#5 = workingStack c.cpu) :
    ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset 880 slot) .double).permitted s.mem = true := by
  intro slot hit
  rw [sp]
  exact ctx.access _ (caller_restore_grants c.toResources slot hit)

#print axioms Replay.permissions
#print axioms Replay.read
#print axioms Replay.keeps_shared
#print axioms Replay.context
#print axioms save_region
#print axioms capture_state
#print axioms start_pair
#print axioms scan_reads
#print axioms sign_reads
#print axioms restore_reads

end Crypto.BlsSimpleSwu.RISCV64
