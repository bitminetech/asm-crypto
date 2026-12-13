import Proofs.BlsPsi.X86ADXMaskTrace

namespace Crypto.BlsPsi.X86_64.ADX

open X86
open Crypto.BlsPsi2 (finiteMask)
open Crypto.BlsPsi2.X86_64 (scans ScanResult scan_many reduce)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def capturedCPU (s : Cpu) := execute capture s
def scannedCPU (s : Cpu) := scans (capturedCPU s) 12
def maskedCPU (s : Cpu) := execute maskCode (scannedCPU s)

structure MaskedHead (s t : Cpu) : Prop where
  pc : t.rip = s.rip+129#64
  stack : t.regs.get .rsp = s.regs.get .rsp-344#64
  point : t.regs.get .rbp = s.regs.get .rdi
  result : t.regs.get .rbx = s.regs.get .rsi
  mem : t.mem = (capturedCPU s).mem
  live : t.ms = none
  mask : t.regs.get .r13 = finiteMask (reduce (capturedCPU s) 12 != 0)

theorem mask_head (s : Cpu) (live : s.ms = none) : MaskedHead s (maskedCPU s) := by
  let saved := capturedCPU s
  let scanned := scannedCPU s
  have capture := capture_effect s live
  have scan : ScanResult saved scanned 12 := scan_many saved capture.live 12
  have finish := mask_state scanned scan.live
  have clear : scanned.regs.get .r13 = 0#64 :=
    (scan.stable .r13 (by decide) (by decide)).trans capture.mask
  refine ⟨?_,?_,?_,?_,finish.mem.trans scan.mem,finish.live,?_⟩
  · exact finish.pc.trans (by rw [scan.pc,show saved.rip = _ from capture.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl)
  · exact (finish.unchanged .rsp (by decide)).trans
      ((scan.stable .rsp (by decide) (by decide)).trans capture.rsp)
  · exact (finish.unchanged .rbp (by decide)).trans
      ((scan.stable .rbp (by decide) (by decide)).trans capture.point)
  · exact (finish.unchanged .rbx (by decide)).trans
      ((scan.stable .rbx (by decide) (by decide)).trans capture.result)
  · exact (finite_mask scanned scan.live clear).trans (congrArg (fun a : Val => finiteMask (a != 0)) scan.accum)

def maskedTrace (s : Cpu) : List Event := headTrace s ++ maskEvents (s.rip+119#64)

theorem through_mask {base : Val} (c : Invocation base) :
    LinkedReplay (wrapper base) c.authority c.cpu (maskedTrace c.cpu) (maskedCPU c.cpu) := by
  have first := through_scan c
  have capture := capture_effect c.cpu c.live
  have scan := scan_many (capturedCPU c.cpu) capture.live 12
  have place : (scannedCPU c.cpu).rip = c.cpu.rip+119#64 := by
    change (scans (capturedCPU c.cpu) 12).rip = _
    rw [scan.pc,show (capturedCPU c.cpu).rip = _ from capture.pc,BitVec.add_assoc]
    rfl
  have code := first.keeps_code (c.rights .wrapper) (c.loaded .wrapper)
  have second := mask_replay (place.trans (congrArg (· + 119#64) c.pc)) code (c.rights .wrapper) scan.live
  rw [place] at second
  exact first.append second

end Crypto.BlsPsi.X86_64.ADX
