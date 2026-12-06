import Proofs.SHA512Block.X86SeedCopyReplay
import Proofs.HMACSHA256.X86Setup
import Proofs.X86_64.TailCopy

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses direct_call)
open Crypto.X86_64.FieldReplay (decodeAt fetch fetch_loaded loaded)
open Crypto.X86_64 (read64_write64)

def seedCall (disp : Val) : Instr := ⟨.call (.rel disp), 5⟩

def seedCallAccess (s : Cpu) : List DataAccess := [⟨true, s.regs.get .rsp - 8#64, 8⟩]

structure SeedCallPlacement (image : List (Array UInt8)) (base : Val) (authority : Authority) (s : Cpu)
    (off : Nat) (disp : Val) : Prop where
  site : s.rip = base + BitVec.ofNat 64 off
  code : loaded image base s
  live : s.ms = none
  grant : PermittedAccesses authority s (seedCall disp) (seedCallAccess s)
  canonical : canonical (s.rip + 5#64 + disp) = true

structure MachineSeedCallView (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) (base : Val) (authority : Authority) (s out : Cpu) (disp : Val) : Prop where
  fetched : fetch decoder image base s = some (seedCall disp)
  grant : PermittedAccesses authority s (seedCall disp) (seedCallAccess s)
  pc : out.rip = s.rip + 5#64 + disp
  stack : out.regs.get .rsp = s.regs.get .rsp - 8#64
  returnWord : out.mem.readSize .q (out.regs.get .rsp) = s.rip + 5#64
  live : out.ms = none

theorem machineSeedCall_replays (decoder : Array UInt8 → Option Instr) (image : List (Array UInt8)) (base : Val) (authority : Authority)
    (s : Cpu) (off : Nat) (disp : Val) (fits : off < 2^64)
    (instruction : decodeAt decoder image off = some (seedCall disp))
    (ready : SeedCallPlacement image base authority s off disp) :
    MachineSeedCallView decoder image base authority s (step (seedCall disp) s) disp := by
  have fetched := fetch_loaded ready.code ready.site fits instruction
  have native := direct_call s disp ready.live ready.canonical
  rw [show step (seedCall disp) s = _ from native]
  refine ⟨fetched, ready.grant, rfl, ?_, ?_, ready.live⟩
  · simp [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_same]
  · simpa [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_same, Value.trunc_q] using
      read64_write64 s.mem (s.regs.get .rsp - 8#64) (s.rip + 5#64)

abbrev SeedCallView := MachineSeedCallView seedDecode

theorem seedCall_replays (image : List (Array UInt8)) (base : Val) (authority : Authority)
    (s : Cpu) (off : Nat) (disp : Val) (fits : off < 2^64)
    (instruction : decodeAt seedDecode image off = some (seedCall disp))
    (ready : SeedCallPlacement image base authority s off disp) :
    SeedCallView image base authority s (step (seedCall disp) s) disp :=
  machineSeedCall_replays seedDecode image base authority s off disp fits instruction ready

end Crypto.SHA512Block.X86_64
