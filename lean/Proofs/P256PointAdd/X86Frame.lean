import Proofs.P256PointAdd.X86ParentPath
import Proofs.HMACSHA256.X86Return

namespace Crypto.P256.PointAdd.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode return_run restoredState restored_stack_and_link)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (decodeChunk moveArgument)
open Crypto.X86_64.FieldReplay (Replay loaded)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

def enter : List Instr :=
  saveSlots.map (fun (reg, width) => ⟨.push .q (.reg reg), width⟩) ++
    [⟨.bin .sub .q (.reg .rsp) (.imm 456#64), 7⟩]

def setup : List Instr :=
  [moveArgument .rbx .rdx, ⟨.lea .q .r15 {ripRel := true, disp := 0x111d#64}, 7⟩,
    ⟨.lea .q .r14 {ripRel := true, disp := 0x1226#64}, 7⟩]

def RCX.copyWord (dst src : GPR) (out inp loadWidth storeWidth : Nat) : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem (fromReg src (BitVec.ofNat 64 inp))), loadWidth⟩,
    ⟨.mov .q (.mem (fromReg dst (BitVec.ofNat 64 out))) (.reg .rcx), storeWidth⟩]

def copyFirst : List Instr :=
  (List.range 12).flatMap fun i => RCX.copyWord .rsp .rdi (8 * i) (8 * i)
    (if i = 0 then 3 else 4) (if i = 0 then 4 else 5)

def copySecond : List Instr :=
  (List.range 12).flatMap fun i => RCX.copyWord .rsp .rsi (96 + 8 * i) (8 * i)
    (if i = 0 then 3 else 4) (if i < 4 then 5 else 8)

def copyInput : List Instr := copyFirst ++ copySecond

def copyOutput : List Instr :=
  (List.range 12).flatMap fun i => RCX.copyWord .rbx .rsp (8 * i) (192 + 8 * i)
    8 (if i = 0 then 3 else 4)

def leave : List Instr := returnCode 456#64 7

theorem wrapper_checked :
    checkPath 0 (enter ++ setup) = true ∧
      checkPath 34 copyInput = true ∧
      checkPath 1441 copyOutput = true ∧
      checkPath 1584 leave = true := by
  decide +kernel

theorem entry_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base)
    (code : loaded image base s) (exec : CodeAuthority image base a)
    (grant : DataGrants a (enter ++ setup) s) (live : (execute (enter ++ setup) s).ms = none) :
    ∃ events, Replay decodeChunk image base a s (enter ++ setup) events (execute (enter ++ setup) s) :=
  path_replay wrapper_checked.1 (by simpa using pc) code exec grant live

theorem input_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 34#64)
    (code : loaded image base s) (exec : CodeAuthority image base a)
    (grant : DataGrants a copyInput s) (live : (execute copyInput s).ms = none) :
    ∃ events, Replay decodeChunk image base a s copyInput events (execute copyInput s) :=
  path_replay wrapper_checked.2.1 pc code exec grant live

theorem output_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 1441#64)
    (code : loaded image base s) (exec : CodeAuthority image base a)
    (grant : DataGrants a copyOutput s) (live : (execute copyOutput s).ms = none) :
    ∃ events, Replay decodeChunk image base a s copyOutput events (execute copyOutput s) :=
  path_replay wrapper_checked.2.2.1 pc code exec grant live

theorem return_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base + 1584#64)
    (code : loaded image base s) (exec : CodeAuthority image base a)
    (grant : DataGrants a leave s) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 456#64 + 48#64)) = true) :
    ∃ events, Replay decodeChunk image base a s leave events (execute leave s) ∧
      execute leave s = restoredState s 456#64 7 := by
  have restored : execute leave s = restoredState s 456#64 7 := return_run s 456#64 7 live target
  have ready : (execute leave s).ms = none := by
    rw [restored, Crypto.HMACSHA256.X86_64.restored_live]
    exact live
  obtain ⟨events, run⟩ := path_replay wrapper_checked.2.2.2 pc code exec grant ready
  exact ⟨events, run, restored⟩

end Crypto.P256.PointAdd.X86_64
