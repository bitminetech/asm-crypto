import Proofs.BlsG1Neg.X86CopyTrace
import Proofs.BlsG1Neg.X86WrapperTrace
import Proofs.BlsG2Neg.X86Prepared
import Proofs.HMACSHA256.X86FrameTrace

namespace Crypto.BlsG2Neg.X86_64

open X86
open Crypto.BlsG1Neg.X86_64 (observations observations_append copyEventsSeries copy_sequence_events
  address_effect copySequence framed frame_enter)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.HMACSHA256.X86_64
  (rangeEvents saveCode returnCode enteredFrame entered_frame_pc entered_frame_live
    frameEnterEvents frameReturnEvents frame_prologue_events frame_return_events)

private theorem plain_trace (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i) :
    observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

theorem entry_events (s : Cpu) (live : s.ms = none) :
    observations entry s = frameEnterEvents .key s.rip (s.regs.get .rsp) ++
      [(s.rip + 14#64, move .rbx .rdi, []), (s.rip + 17#64, move .rbp .rsi, [])] :=
  Crypto.BlsG1Neg.X86_64.entry_events s live

theorem arguments_events (s : Cpu) (live : s.ms = none) :
    observations arguments s =
      [(s.rip, address .rdi .rbx 96#64 4, []), (s.rip + 4#64, address .rsi .rbp 96#64 4, [])] := by
  simp only [arguments, observations]
  rw [address_effect _ .rdi .rbx 96 4 live]
  rfl

theorem exit_events (s : Cpu) (live : s.ms = none) :
    observations afterCall s = frameReturnEvents .key s.rip (s.regs.get .rsp) := by
  change observations (returnCode 8#64 4) s = _
  have agrees : ∀ i ∈ returnCode 8#64 4, ∀ t,
      localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i found t
    simp only [returnCode, Crypto.HMACSHA256.X86_64.returnSlots, List.map, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [plain_trace _ _ agrees]
  exact frame_return_events .key s live

set_option maxRecDepth 8192 in
private theorem coordinate_events (s : Cpu) (off : Val) (srcLength dstLength : Nat) (live : s.ms = none) :
    observations (copyCoordinate off srcLength dstLength) s =
      [(s.rip, address .rcx .rbp off srcLength, []),
       (s.rip + BitVec.ofNat 64 srcLength, address .rdx .rbx off dstLength, [])] ++
        copyEventsSeries (s.rip + BitVec.ofNat 64 srcLength + BitVec.ofNat 64 dstLength)
          (s.regs.get .rbp + off) (s.regs.get .rbx + off) 12 := by
  rw [copyCoordinate, observations_append, copy_start_effect _ _ _ _ live]
  change _ ++ observations (copySequence 12) (startCopy s off srcLength dstLength) = _
  rw [copy_sequence_events _ _ (show (startCopy s off srcLength dstLength).ms = none from live)]
  simp only [observations, address_effect _ .rcx .rbp off srcLength live]
  simp (config := {decide := true}) only [startCopy, Regs.get_set_ne, Regs.get_set_same]
  rfl

private theorem prefix_shape (s : Cpu) (live : s.ms = none) :
    observations beforeCall s =
      observations entry s ++ observations (copyCoordinate 0 4 3) (framed s) ++
        observations (copyCoordinate 192 7 7) (firstCopy s) ++ observations arguments (secondCopy s) := by
  unfold beforeCall
  have init : execute entry s = framed s := frame_enter s live
  simp only [observations_append, execute_append, init]
  rfl

def prefixEvents (pc sp src dst : Val) : List Event :=
  frameEnterEvents .key pc sp ++
    [(pc + 14#64, move .rbx .rdi, []), (pc + 17#64, move .rbp .rsi, [])] ++
    [(pc + 20#64, address .rcx .rbp 0 4, []), (pc + 24#64, address .rdx .rbx 0 3, [])] ++
    copyEventsSeries (pc + 27#64) src dst 12 ++
    [(pc + 195#64, address .rcx .rbp 192 7, []), (pc + 202#64, address .rdx .rbx 192 7, [])] ++
    copyEventsSeries (pc + 209#64) (src + 192#64) (dst + 192#64) 12 ++
    [(pc + 377#64, address .rdi .rbx 96 4, []), (pc + 381#64, address .rsi .rbp 96 4, [])]

set_option maxRecDepth 8192 in
theorem prefix_events (s : Cpu) (live : s.ms = none) :
    observations beforeCall s = prefixEvents s.rip (stack s) (source s) (destination s) := by
  obtain ⟨src, dst, _, liveFrame⟩ := framed_public s
  have x := coordinate_copy (framed s) 0 4 3 (liveFrame.trans live)
  have liveX : (firstCopy s).ms = none := x.live
  have z := coordinate_copy (firstCopy s) 192 7 7 liveX
  have liveZ : (secondCopy s).ms = none := z.live
  have pcX : (firstCopy s).rip = s.rip + 195#64 := by
    change (execute (copyCoordinate 0 4 3) (framed s)).rip = _
    rw [x.pc]
    change s.rip + 20#64 + 4#64 + 3#64 + 168#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have pcZ : (secondCopy s).rip = s.rip + 377#64 := by
    change (execute (copyCoordinate 192 7 7) (firstCopy s)).rip = _
    rw [z.pc, pcX]
    simp only [BitVec.add_assoc]
    rfl
  have srcX : (firstCopy s).regs.get .rbp = source s := (x.kept _ (by decide) (by decide) (by decide)).trans src
  have dstX : (firstCopy s).regs.get .rbx = destination s := (x.kept _ (by decide) (by decide) (by decide)).trans dst
  rw [prefix_shape _ live, entry_events _ live, coordinate_events _ _ _ _ (liveFrame.trans live),
    coordinate_events _ _ _ _ liveX, arguments_events _ liveZ, src, dst, pcX, pcZ, srcX, dstX]
  change _ ++ _ ++ _ ++ _ = _
  have zero (v : Val) : v + 0 = v := BitVec.add_zero v
  simp only [framed, prefixEvents, stack, zero, List.append_assoc, BitVec.add_assoc]
  rfl

end Crypto.BlsG2Neg.X86_64
