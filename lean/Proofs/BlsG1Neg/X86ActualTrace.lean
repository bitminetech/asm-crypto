import Proofs.BlsG1Neg.X86ActualRights
import Proofs.BlsG1Neg.X86WrapperTrace

namespace Crypto.BlsG1Neg.X86Profiles
open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (observations observations_append copyEventsSeries
  copySequence copy_sequence_events address address_effect)

def entryEvents (pc : Val) (_sp : Val) : List Event :=
  [(pc, ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩, [])]

theorem entry_events (s : Cpu) (_live : s.ms = none) :
    observations entry s = entryEvents s.rip (s.regs.get .rsp) := rfl

theorem coordinate_events (s : Cpu) (off : Val) (width : Nat) (live : s.ms = none) :
    observations (copyCoordinate off width) s =
      [(s.rip, address .rcx .rdi off width, []),
       (s.rip + BitVec.ofNat 64 width, address .rdx .rsi off width, [])] ++
        copyEventsSeries (s.rip + BitVec.ofNat 64 width + BitVec.ofNat 64 width)
          (s.regs.get .rdi + off) (s.regs.get .rsi + off) 6 := by
  rw [copyCoordinate, observations_append, copy_start_effect _ _ _ live]
  change _ ++ observations (copySequence 6) (startCopy s off width) = _
  rw [copy_sequence_events _ _ (show (startCopy s off width).ms = none from live)]
  simp only [observations, address_effect _ .rcx .rdi off width live]
  simp (config := {decide := true}) [startCopy, Regs.get_set_ne, Regs.get_set_same,
    address, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses]

theorem stage_events (s : Cpu) (live : s.ms = none) :
    observations stagedCopy s =
      [(s.rip, address .rcx .rdi 48 4, []), (s.rip + 4#64, address .rdx .rsp 0 4, [])] ++
        copyEventsSeries (s.rip + 8#64) (s.regs.get .rdi + 48#64) (s.regs.get .rsp) 6 := by
  rw [stagedCopy, observations_append, stage_start_effect _ live]
  change _ ++ observations (Crypto.BlsG1Neg.X86_64.copySequence 6) (stageStart s) = _
  rw [copy_sequence_events _ _ (show (stageStart s).ms = none from live)]
  simp only [observations, address_effect _ .rcx .rdi 48 4 live]
  simp (config := {decide := true}) [stageStart, Regs.get_set_ne, Regs.get_set_same, address,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, BitVec.add_assoc]

theorem args_events (s : Cpu) (live : s.ms = none) :
    observations arguments s =
      [(s.rip, address .rdi .rsp 0 4, []), (s.rip + 4#64, address .rsi .rsi 48 4, [])] := by
  simp only [arguments, observations]
  rw [address_effect _ .rdi .rsp 0 4 live]
  rfl

def prefixEvents (pc sp src dst : Val) : List Event :=
  entryEvents pc sp ++
    [(pc + 4#64, address .rcx .rdi 0 3, []), (pc + 7#64, address .rdx .rsi 0 3, [])] ++
    copyEventsSeries (pc + 10#64) src dst 6 ++
    [(pc + 94#64, address .rcx .rdi 96 4, []), (pc + 98#64, address .rdx .rsi 96 4, [])] ++
    copyEventsSeries (pc + 102#64) (src + 96#64) (dst + 96#64) 6 ++
    [(pc + 186#64, address .rcx .rdi 48 4, []), (pc + 190#64, address .rdx .rsp 0 4, [])] ++
    copyEventsSeries (pc + 194#64) (src + 48#64) (sp - 56#64) 6 ++
    [(pc + 278#64, address .rdi .rsp 0 4, []), (pc + 282#64, address .rsi .rsi 48 4, [])]

set_option maxRecDepth 8192 in
theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi) := by
  have ep := entry_public s
  have active : (entered s).ms = none := ep.2.2.2.2.trans live
  have x := coordinate_copy (entered s) 0 3 active
  have z := coordinate_copy (firstCopy s) 96 4 x.live
  have y := staged_copy (secondCopy s) z.live
  have liveX : (firstCopy s).ms = none := x.live
  have liveZ : (secondCopy s).ms = none := z.live
  have liveY : (staged s).ms = none := y.live
  have pcX : (firstCopy s).rip = s.rip + 94#64 := by change (execute (copyCoordinate 0 3) (entered s)).rip = _; rw [x.pc, ep.2.2.2.1]; simp [BitVec.add_assoc]
  have pcZ : (secondCopy s).rip = s.rip + 186#64 := by change (execute (copyCoordinate 96 4) (firstCopy s)).rip = _; rw [z.pc, pcX]; simp [BitVec.add_assoc]
  have pcY : (staged s).rip = s.rip + 278#64 := by change (execute stagedCopy (secondCopy s)).rip = _; rw [y.pc, pcZ]; simp [BitVec.add_assoc]
  have srcX : (firstCopy s).regs.get .rdi = s.regs.get .rdi := (x.kept .rdi (by decide) (by decide) (by decide)).trans ep.1
  have dstX : (firstCopy s).regs.get .rsi = s.regs.get .rsi := (x.kept .rsi (by decide) (by decide) (by decide)).trans ep.2.1
  have srcZ : (secondCopy s).regs.get .rdi = s.regs.get .rdi := (z.kept .rdi (by decide) (by decide) (by decide)).trans srcX
  have spX : (firstCopy s).regs.get .rsp = s.regs.get .rsp - 56#64 := (x.kept .rsp (by decide) (by decide) (by decide)).trans ep.2.2.1
  have spZ : (secondCopy s).regs.get .rsp = s.regs.get .rsp - 56#64 := (z.kept .rsp (by decide) (by decide) (by decide)).trans spX
  unfold beforeCall
  simp only [observations_append, execute_append, entry_effect s live]
  change observations entry s ++ observations (copyCoordinate 0 3) (entered s) ++
    observations (copyCoordinate 96 4) (firstCopy s) ++ observations stagedCopy (secondCopy s) ++
    observations arguments (staged s) = _
  rw [entry_events _ live, coordinate_events _ _ _ active, coordinate_events _ _ _ liveX,
    stage_events _ liveZ, args_events _ liveY, ep.1, ep.2.1, ep.2.2.2.1,
    srcX, dstX, pcX, srcZ, spZ, pcZ, pcY]
  have zero (v : Val) : v + 0 = v := BitVec.add_zero v
  simp only [prefixEvents, zero, List.append_assoc, BitVec.add_assoc]
  rfl

def exitEvents (pc sp : Val) : List Event :=
  [(pc, ⟨.mov .d (.reg .rax) (.imm 0), 5⟩, []),
   (pc + 5#64, ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩, []),
   (pc + 9#64, ⟨.ret, 1⟩, [⟨false, sp + 56#64, 8⟩])]

theorem exit_events (s : Cpu) (live : s.ms = none) :
    observations afterCall s = exitEvents s.rip (s.regs.get .rsp) := by
  simp only [afterCall, observations]
  rw [Crypto.BlsG1Neg.X86_64.status_effect _ live,
    Crypto.HMACSHA256.X86_64.release_step _ _ _ (by exact live)]
  simp (config := {decide := true}) [exitEvents, Crypto.BlsG1Neg.X86_64.clearStatus,
    Crypto.HMACSHA256.X86_64.releaseFrame, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

#print axioms exit_events
#print axioms prefix_events
#print axioms entry_events
end Crypto.BlsG1Neg.X86Profiles
