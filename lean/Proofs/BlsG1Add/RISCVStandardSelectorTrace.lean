import Proofs.BlsG1Add.RISCVStandardSelectDone
import Proofs.BlsG1Add.RISCVPublic

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations run_core)
open Public (public_fragment publicPath)
open Crypto.Poly1305.RISCV64 (PublicFlow)

def selectorRegisters : List Reg := [0#5,1#5,2#5,10#5,11#5,12#5,13#5]
def scanRegisters (compare : Bool) : List Reg := selectorRegisters ++
  (if compare then [7#5,29#5,30#5] else [7#5,29#5])
def fillRegisters : List Reg := selectorRegisters ++ [7#5,29#5,30#5]
def copyRegisters : List Reg := selectorRegisters ++ [7#5,29#5]

private theorem scan_public (compare : Bool) {s t : CPU} (same : PublicFlow (scanRegisters compare) s t)
    (n : Nat) : scanTrace compare s n = scanTrace compare t n ∧
      PublicFlow (scanRegisters compare) (scanLoop compare s n) (scanLoop compare t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have check : (publicPath (aesOps (scanCode compare)) (scanRegisters compare)).any
        (fun after => (scanRegisters compare).all after.contains) = true := by cases compare <;> decide +kernel
    obtain ⟨eq, flow⟩ := public_fragment check ih.2
    have model (x : CPU) : Crypto.AES128CTR.RISCV64.runDecoded (aesOps (scanCode compare)) x =
        execute (scanCode compare) x := run_core _ _
    simp only [model] at flow
    exact ⟨congrArg₂ List.append ih.1 eq,flow⟩

theorem probe_public (p : Probe) {s t : CPU} (same : PublicFlow selectorRegisters s t) :
    probeTrace p s = probeTrace p t ∧ PublicFlow selectorRegisters (probeResult p s) (probeResult p t) := by
  have setup : (publicPath p.setup selectorRegisters).any
      (fun after => (scanRegisters p.compare).all after.contains) = true := by cases p <;> decide +kernel
  obtain ⟨head,initial⟩ := public_fragment setup same
  obtain ⟨loop,ongoing⟩ := scan_public p.compare initial 6
  let u := scanLoop p.compare (Crypto.AES128CTR.RISCV64.runDecoded p.setup s) 6
  let v := scanLoop p.compare (Crypto.AES128CTR.RISCV64.runDecoded p.setup t) 6
  have left := finish_probe p u
  have right := finish_probe p v
  have endTrace : observations p.finish u = observations p.finish v := by
    simp only [Probe.finish, observations, Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance]
    rw [show u.pc = v.pc from ongoing.pc]
  refine ⟨congrArg₂ List.append (congrArg₂ List.append head loop) endTrace,
    left.pc.trans (congrArg (·+8#64) ongoing.pc |>.trans right.pc.symm), ?_⟩
  intro r known
  have different : r ≠ p.flag := by
    intro eq
    subst r
    cases p <;> exact (by decide : ¬ _ ∈ selectorRegisters) known
  change (Crypto.AES128CTR.RISCV64.runDecoded p.finish u).reg r =
    (Crypto.AES128CTR.RISCV64.runDecoded p.finish v).reg r
  rw [left.saved r different,right.saved r different]
  exact ongoing.regs r (List.mem_append_left _ known)

private theorem all_probes_public {s t : CPU} (same : PublicFlow selectorRegisters s t) :
    scanTraceAll s = scanTraceAll t ∧ PublicFlow selectorRegisters (scanned s) (scanned t) := by
  obtain ⟨s1,p1⟩ := probe_public .sameS same
  obtain ⟨s2,p2⟩ := probe_public .sameU p1
  obtain ⟨s3,p3⟩ := probe_public .secondZero p2
  obtain ⟨s4,p4⟩ := probe_public .firstZero p3
  exact ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append s1 s2) s3) s4,p4⟩

private theorem filling_public {s t : CPU} (same : PublicFlow fillRegisters s t) (n : Nat) :
    fillTrace s n = fillTrace t n ∧ PublicFlow fillRegisters (fillLoop s n) (fillLoop t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have check : (publicPath (aesOps fillCode) fillRegisters).any
        (fun after => fillRegisters.all after.contains) = true := by decide +kernel
    obtain ⟨eq, flow⟩ := public_fragment check ih.2
    have model (x : CPU) : Crypto.AES128CTR.RISCV64.runDecoded (aesOps fillCode) x = execute fillCode x := run_core _ _
    simp only [model] at flow
    exact ⟨congrArg₂ List.append ih.1 eq,flow⟩

private theorem prep_public {s t : CPU} (same : PublicFlow selectorRegisters s t) :
    prepTrace s = prepTrace t ∧ PublicFlow copyRegisters (readyLoop s) (readyLoop t) := by
  obtain ⟨first,afterProbes⟩ := all_probes_public same
  have fillCheck : (publicPath (aesOps setupFill) selectorRegisters).any
      (fun after => fillRegisters.all after.contains) = true := by decide +kernel
  obtain ⟨setup,afterSetup⟩ := public_fragment fillCheck afterProbes
  have start (x : CPU) : Crypto.AES128CTR.RISCV64.runDecoded (aesOps setupFill) (scanned x) = fillStart x :=
    run_core _ _
  simp only [start] at afterSetup
  obtain ⟨materialize,afterFill⟩ := filling_public afterSetup 6
  have loopCheck : (publicPath (aesOps setupLoop) fillRegisters).any
      (fun after => copyRegisters.all after.contains) = true := by decide +kernel
  obtain ⟨final,loopReady⟩ := public_fragment loopCheck afterFill
  have endModel (x : CPU) : Crypto.AES128CTR.RISCV64.runDecoded (aesOps setupLoop) (fillLoop (fillStart x) 6) =
      readyLoop x := run_core _ _
  simp only [endModel] at loopReady
  exact ⟨congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append first setup) materialize) final,loopReady⟩

private theorem copying_public {s t : CPU} (same : PublicFlow copyRegisters s t) (n : Nat) :
    loopTrace s n = loopTrace t n ∧ PublicFlow copyRegisters (selectLoop s n) (selectLoop t n) := by
  induction n with
  | zero => exact ⟨rfl,same⟩
  | succ n ih =>
    have check : (publicPath (aesOps iterationCode) copyRegisters).any
        (fun after => copyRegisters.all after.contains) = true := by decide +kernel
    obtain ⟨eq, flow⟩ := public_fragment check ih.2
    have model (x : CPU) : Crypto.AES128CTR.RISCV64.runDecoded (aesOps iterationCode) x =
        execute iterationCode x := run_core _ _
    simp only [model] at flow
    exact ⟨congrArg₂ List.append ih.1 eq,flow⟩

theorem selector_public {s t : CPU} (same : PublicFlow selectorRegisters s t) :
    selectTrace s = selectTrace t := by
  obtain ⟨prep,start⟩ := prep_public same
  obtain ⟨loop,last⟩ := copying_public start 18
  have check : (publicPath (aesOps selectorReturn) copyRegisters).any
      (fun after => ([] : List Reg).all after.contains) = true := by decide +kernel
  obtain ⟨exit,_⟩ := public_fragment check last
  exact congrArg₂ List.append (congrArg₂ List.append prep loop) exit

end Crypto.BlsG1Add.Standard.RISCV64
