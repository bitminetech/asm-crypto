import Proofs.BlsFpPow.ARMStandardFromScan
import Proofs.BlsFpPow.ARMStandardTableLoop

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFpPow.ARM64 (startScan begin_scan)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

def scanInit : List Instr := [startScan]

theorem scan_init_bytes : Checked 148 scanInit := by decide +kernel

def keepOutput (r : Nat) : Bool := decide (r = 19 ∨ r = 20)

theorem scan_init_frame (s : State) : RegisterFrame keepOutput s (runDecoded scanInit s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem from_table {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (table : TableAt c s a 16)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out a 0 c.exponentWords.value := by
  let ready := runDecoded scanInit s
  have start : ready = (s.writeReg64 .x21 95#64).advancePC := by
    change execute startScan s = _
    exact begin_scan s
  have live : ready.status = .Running := by rw [start]; exact table.live
  have atInit : s.pc = base + 148#64 := by simpa using table.pc
  have readyPC : ready.pc = base + 152#64 := by
    rw [start]
    change s.pc + 4#64 = _
    rw [atInit]; bv_omega
  have memory : ready.mem = s.mem := by rw [start]; rfl
  have stack : ready.sp = s.sp := by rw [start]; rfl
  have index : ready.readReg64 .x21 = 95#64 := by
    rw [start]
    simp [State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x21]
  have regs := scan_init_frame s
  obtain ⟨early, _, setup⟩ := wrapper_fragment scan_init_bytes atInit wrapper live
  have working : WorkingMemory c ready := by
    refine ⟨stack.trans table.work.stack, ?_, ?_, ?_, ?_⟩
    · intro p outside; rw [memory]; exact table.work.sameOutsideStack p outside
    · intro p len read; rw [memory]; exact table.work.readable p len read
    · intro p len; rw [memory]; exact table.work.writable p len
    · intro p saved; rw [memory]; exact table.work.saved p saved
  have entries : ∀ j : Fin 16,
      (readWords ready.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val := by
    intro j; rw [memory]; exact table.entries j j.isLt
  obtain ⟨out, late, path, result⟩ := from_scan c a working live readyPC index
    ((regs.regs 19#5 (by decide)).trans table.destination) ((regs.regs 20#5 (by decide)).trans table.address)
    entries (setup.keeps_code wrapper) (setup.keeps_code product)
  exact ⟨out, early ++ late, setup.append path, result⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem from_seeded_table {base : Word} (c : Invocation base) {s : State} (a : Fp)
    (seeded : TableAt c s a 2)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ RoundEntry c out a 0 c.exponentWords.value := by
  obtain ⟨mid, early, build, full⟩ := fill_table c s a 14 (by decide) seeded wrapper product
  obtain ⟨out, late, path, result⟩ := from_table c a full (build.keeps_code wrapper) (build.keeps_code product)
  exact ⟨out, early ++ late, build.append path, result⟩

end Crypto.BlsFpPow.ARM64.Standard
