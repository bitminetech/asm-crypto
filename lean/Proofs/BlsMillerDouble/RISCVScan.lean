import Proofs.BlsMillerDouble.RISCVTest
import Proofs.BlsMillerDouble.RISCVWalk
import Proofs.BlsMiller.RISCVLoop
import Proofs.BlsG2Add.RISCVFillNative

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4100000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64 (DataGrants observations observations_append
  observations_length run_core linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.BlsG2Double.RISCV64 (aesOps loopEvents loop loop_count testArgs testCycle
  scan_loop scanStart scan_setup test_grants)
open Crypto.BlsG2Add.RISCV64 (execute_keeps_reg loop_keeps_reg)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Path fragment_path loop_path read_window)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def scanEvents (s : CPU) :=
  observations (aesOps testArgs) s ++ loopEvents testCycle (scanStart s) 12 ++
  observations (aesOps [skip]) (tested s)

def routed (s : CPU) := execute [skip] (tested s)

theorem routed_eq (s : CPU) : routed s = skip.step (tested s) := by
  unfold routed execute
  rw [List.foldl_cons, List.foldl_nil]

theorem scan_path {start s : CPU} {l : Layout} {own : Nat} (ready : Ready start l own s 240) :
    Path false start s (scanEvents s) (routed s) := by
  let scan := scanStart s
  have args := scan_setup s
  have pcScan : scan.pc = start.pc + 248#64 := by
    rw [show scan.pc = s.pc+8#64 from args.pc,ready.pc,BitVec.add_assoc]
    rfl
  have first := fragment_path (ops := testArgs) ready.ctx.placed ready.pc exact_fragments.1
    (DataGrants.no_memory _ _ rfl)
  have traceScan : Path false start scan (loopEvents testCycle scan 12) (tested s) := by
    apply loop_path (ops := testCycle) (off := 248) (first.keeps_placed ready.ctx.placed)
      exact_fragments.2.1 12
    · intro n ni
      have step := (scan_loop scan args.count n (by omega)).2
      rw [if_neg (by omega)] at step
      exact step.trans pcScan
    · intro n ni
      have seen := (scan_loop scan args.count n (by omega)).1
      change DataGrants (aesOps testCycle) (loop testCycle n scan)
      apply test_grants
      have source : s.reg 18#5 = l.t := ready.pointers.point
      rw [seen.cursor,seen.memory,args.memory,args.cursor,source]
      rw [show 192#64 = BitVec.ofNat 64 192 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      have window := read_window (ready.ctx.bounds.space.valid.valid .state)
        (ready.ctx.bounds.aligned.bank .state)
        (m := s.mem) (fun p h => ready.ctx.memory.reads p (.inr (.inl h)))
      exact window (192+8*n) (by omega) (by change 192+8*n+8 ≤ 288; omega)
  have prefixPath := first.append traceScan
  have pc : (tested s).pc = start.pc + BitVec.ofNat 64 264 := by
    rw [(test_frame _).2,ready.pc,BitVec.add_assoc]
    rfl
  have last := fragment_path (ops := [skip]) (prefixPath.keeps_placed ready.ctx.placed)
    pc exact_fragments.2.2.1 (DataGrants.no_memory _ _ rfl)
  exact prefixPath.append last

def scanSafe (r : Reg) : Bool :=
  (aesOps testArgs).all (fun op => op.registerTarget != some r) &&
  (aesOps testCycle).all (fun op => op.registerTarget != some r) &&
  (aesOps [skip]).all (fun op => op.registerTarget != some r)

theorem scan_keep (s : CPU) (r : Reg) (h : scanSafe r = true) :
    (routed s).reg r = s.reg r := by
  simp only [scanSafe,Bool.and_eq_true] at h
  exact (execute_keeps_reg (tested s) [skip] r h.2).trans
    ((loop_keeps_reg (scanStart s) testCycle r h.1.2 12).trans (execute_keeps_reg s testArgs r h.1.1))

theorem scan_saved (s : CPU) (i : Fin 13) :
    (routed s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register :=
  scan_keep _ _ ((show ∀ j : Fin 13, scanSafe (frameSlot j.val).register = true by decide +kernel) i)

theorem scan_pointers {l : Layout} {s : CPU} (p : Pointers l s) : Pointers l (routed s) :=
  ⟨(scan_keep s 18 (by decide)).trans p.point,(scan_keep s 19 (by decide)).trans p.affine,
   (scan_keep s 19 (by decide)).trans p.scalar,(scan_keep s 9 (by decide)).trans p.line,
   (scan_keep s 20 (by decide)).trans p.work,(scan_keep s 2 (by decide)).trans p.sp⟩

private theorem empty_regs (s t : CPU) : ∀ r ∈ ([] : List Reg), s.reg r = t.reg r := by simp

private theorem single_reg {s t : CPU} {r : Reg} (agree : s.reg r = t.reg r) :
    ∀ q ∈ [r], s.reg q = t.reg q := by
  intro q h
  obtain rfl := List.mem_singleton.mp h
  exact agree

private theorem linear_end (ops : List Op) {s t : CPU} (linear : (aesOps ops).all Crypto.AES128CTR.RISCV64.Op.linear = true)
    (pc : s.pc = t.pc) : (execute ops s).pc = (execute ops t).pc := by
  rw [← run_core ops s,← run_core ops t]
  change (Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s).pc =
    (Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) t).pc
  rw [linear_run_pc _ _ linear,linear_run_pc _ _ linear,pc]

private theorem access_free_public {ops : List Op} {s t : CPU}
    (checked : sizedPhaseChecked 0 [] [] (aesOps ops) = true) (straight : publicPath (aesOps ops) = true)
    (pc : s.pc = t.pc) : observations (aesOps ops) s = observations (aesOps ops) t := by
  exact sized_phase_public checked straight pc (empty_regs _ _)

private theorem test_cycle_public {s t : CPU} (pc : s.pc = t.pc)
    (ptr : s.reg 29#5 = t.reg 29#5) :
    observations (aesOps testCycle) s = observations (aesOps testCycle) t := by
  let first := testCycle.take 1
  let last := testCycle.drop 1
  have front : observations (aesOps first) s = observations (aesOps first) t := by
    exact sized_phase_public (extent := 8) (read := [29#5]) (write := []) (by decide +kernel)
      (by decide +kernel) pc (single_reg ptr)
  have tail := access_free_public (ops := last) (by decide +kernel) (by decide +kernel)
    (linear_end first (by decide +kernel) pc)
  rw [show aesOps testCycle = aesOps first ++ aesOps last from rfl, observations_append, observations_append]
  exact congrArg₂ List.append front (by rw [show aesOps first = first.map .core from rfl,run_core,run_core]; exact tail)

private theorem scan_public {s t : CPU} (pc : s.pc = t.pc) (src : s.reg 18#5 = t.reg 18#5)
    (n : Nat) (fits : n ≤ 12) : loopEvents testCycle (scanStart s) n = loopEvents testCycle (scanStart t) n := by
  have a := scan_setup s
  have b := scan_setup t
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x,xa⟩ := scan_loop (scanStart s) a.count n (by omega)
    obtain ⟨y,ya⟩ := scan_loop (scanStart t) b.count n (by omega)
    have here : (loop testCycle n (scanStart s)).pc = (loop testCycle n (scanStart t)).pc := by
      rw [xa,ya,a.pc,b.pc,pc]
    have p : (loop testCycle n (scanStart s)).reg 29#5 = (loop testCycle n (scanStart t)).reg 29#5 := by
      rw [x.cursor,y.cursor,a.cursor,b.cursor,src]
    exact congrArg₂ List.append (ih (by omega)) (test_cycle_public here p)


theorem scan_events_public {s t : CPU} (pc : s.pc = t.pc) (src : s.reg 18 = t.reg 18) :
    scanEvents s = scanEvents t := by
  have lastPC : (tested s).pc = (tested t).pc := by rw [(test_frame _).2,(test_frame _).2,pc]
  exact congrArg₂ List.append (congrArg₂ List.append
    (access_free_public (ops := testArgs) (by decide +kernel) (by decide +kernel) pc)
    (scan_public pc src 12 (by decide)))
    (access_free_public (ops := [skip]) (by decide +kernel) (by decide +kernel) lastPC)

theorem scan_length (s : CPU) :
    (scanEvents s).length = testArgs.length + 12 * testCycle.length + 1 := by
  simp only [scanEvents,List.length_append,observations_length,loop_count,aesOps,List.length_map]
  rfl

#print axioms routed_eq
#print axioms scan_path
#print axioms scan_keep
#print axioms scan_saved
#print axioms scan_pointers
#print axioms scan_events_public
#print axioms scan_length

end Crypto.BlsMillerDouble.RISCV64
