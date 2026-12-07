import Proofs.BlsPsi.RISCVContext
import Proofs.BlsPsi.RISCVScanMany

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2.RISCV64 (scanMany scanSchedule)
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFp2Inverse.RISCV64 (range_read)

def savedCPU (s : CPU) := runDecoded pushFrame s
def scanCPU (s : CPU) := runDecoded scanArgs (savedCPU s)
def scannedCPU (s : CPU) := scanMany (scanCPU s) 12

def headTrace (s : CPU) : List (List Access) :=
  observations pushFrame s ++ observations scanArgs (savedCPU s) ++
    scanSchedule (s.pc+40#64) (s.reg 10+192#64) 12

structure ScanEntry (s t : CPU) : Prop where
  pc : t.pc = s.pc+40#64
  point : t.reg 18 = s.reg 10
  result : t.reg 9 = s.reg 11
  sp : t.reg 2 = s.reg 2-400#64
  src : t.reg 29 = s.reg 10+192#64
  count : t.reg 7 = 12#64
  accumulator : t.reg 5 = 0#64
  memory : t.mem = (savedCPU s).mem

theorem scan_entry (s : CPU) : ScanEntry s (scanCPU s) := by
  have frame : SavedFrame s (savedCPU s) := frame_effect s
  obtain ⟨pc,mem,point,result,sp,src,count,acc⟩ := scan_arguments (savedCPU s)
  have input : (savedCPU s).reg 10 = s.reg 10 := frame.stable _ (by decide)
  refine ⟨?_,point.trans input,result.trans (frame.stable _ (by decide)),sp.trans frame.sp,src.trans (congrArg (· + 192#64) input),count,acc,mem⟩
  exact pc.trans (by rw [frame.pc,BitVec.add_assoc]; rfl)

theorem through_scan {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu (headTrace c.cpu) (scannedCPU c.cpu) := by
  have frame := frame_replay c
  have facts : SavedFrame c.cpu (savedCPU c.cpu) := frame_effect c.cpu
  have mapping : Context c (savedCPU c.cpu) := (Context.initial c).advance frame
  have args : Replay riscvInstructions base (savedCPU c.cpu) (observations scanArgs (savedCPU c.cpu)) (scanCPU c.cpu) :=
    scan_args_replay (facts.pc.trans (congrArg (· + 28#64) c.pc)) (mapping.mapped.loaded .wrapper)
      (mapping.mapped.grants .wrapper)
  have scan := scan_entry c.cpu
  have ctx := mapping.advance args
  have ready (i : Nat) (fits : i < 12) :
      (Access.read ((scanCPU c.cpu).reg 29 + BitVec.ofNat 64 (8 * i)) .double).permitted (scanCPU c.cpu).mem = true := by
    rw [scan.src,BitVec.add_assoc,← show BitVec.ofNat 64 192 = 192#64 from rfl,← BitVec.ofNat_add]
    exact ctx.permission _ (range_read c.point.extent c.point.aligned c.readPoint _
      (by omega) (by change 192+8 * i+8 ≤ 288; omega))
  have loop := scans_replay (scan.pc.trans (congrArg (· + 40#64) c.pc))
    (ctx.mapped.loaded .wrapper) (ctx.mapped.grants .wrapper) ready scan.count 12 (by decide)
  rw [scan.pc,scan.src] at loop
  exact append_replay (append_replay frame args) loop

end Crypto.BlsPsi.RISCV64
