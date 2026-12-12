import Proofs.Ed25519PointDecode.RISCV64Segments

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Width reg_put reg_advance)
open Crypto.Poly1305.RISCV64 (Op scalar execute decodeChunk dataEvents callerLeave
  caller_leave_execution caller_return_pc caller_return_memory caller_return_stack caller_return_slot
  reloadedFrame frameSlotAddress)
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64.SailPort (RAMWindow ChunkPacked)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlots)

def outputWord (input output : Addr) : List Op :=
  [scalar (.load .double 5 2 input) 2, scalar (.store .double 5 8 output) 4]

def outputCoordinates : List Op :=
  outputWord 96 0 ++ outputWord 104 8 ++ outputWord 112 16 ++ outputWord 120 24 ++
  outputWord 0 32 ++ outputWord 8 40 ++ outputWord 16 48 ++ outputWord 24 56 ++
  [scalar (.addi 5 0 1) 2, scalar (.store .double 5 8 64) 4,
   scalar (.store .double 0 8 72) 4, scalar (.store .double 0 8 80) 4,
   scalar (.store .double 0 8 88) 4]

theorem outputCoordinates_decoded : (image 174 21).mapM decodeChunk = some outputCoordinates := by
  decide +kernel

private def storedWord (s : CPU) (input output : Addr) :=
  s.mem.write64 (s.reg 8#5 + output) (s.mem.read64 (s.reg 2#5 + input))

theorem outputWord_effect (input output : Addr) (s : CPU) :
    let t := execute (outputWord input output) s
    t.pc = s.pc + 6#64 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 8#5 = s.reg 8#5 ∧
    t.mem = storedWord s input output := by
  simp [outputWord, storedWord, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.store, Width.load,
    CPU.advance, CPU.write, CPU.put, CPU.reg, BitVec.add_assoc]

def outputPairs : List (Addr × Addr) :=
  [(96, 0), (104, 8), (112, 16), (120, 24), (0, 32), (8, 40), (16, 48), (24, 56)]

def copyCoordinates (m : Arm64.Memory) (sp out : Addr) : List (Addr × Addr) → Arm64.Memory
  | [] => m
  | (i, j) :: slots => copyCoordinates (m.write64 (out + j) (m.read64 (sp + i))) sp out slots

def originalCoordinateWrites (source m : Arm64.Memory) (sp out : Addr) :
    List (Addr × Addr) → Arm64.Memory
  | [] => m
  | (i, j) :: slots =>
      originalCoordinateWrites source (m.write64 (out + j) (source.read64 (sp + i))) sp out slots

theorem copyCoordinates_from_source (source m : Arm64.Memory) (sp out : Addr)
    (slots : List (Addr × Addr))
    (reads : ∀ pair ∈ slots, m.read64 (sp + pair.1) = source.read64 (sp + pair.1))
    (disjoint : ∀ a ∈ slots, ∀ b ∈ slots, ∀ i : Fin 8,
      8 ≤ (sp + b.1 + BitVec.ofNat 64 i.val - (out + a.2)).toNat) :
    copyCoordinates m sp out slots = originalCoordinateWrites source m sp out slots := by
  induction slots generalizing m with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨input, output⟩ := head
    simp only [copyCoordinates, originalCoordinateWrites, reads _ List.mem_cons_self]
    apply ih
    · intro pair member
      calc
        _ = m.read64 (sp + pair.1) := by
          apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
          intro i
          exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
            (disjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ member) i)
        _ = _ := reads _ (List.mem_cons_of_mem _ member)
    · intro a left b right i
      exact disjoint a (List.mem_cons_of_mem _ left) b (List.mem_cons_of_mem _ right) i

set_option maxHeartbeats 4000000 in
theorem outputCoordinates_effect (s : CPU) :
    let t := execute outputCoordinates s
    let out := s.reg 8#5
    let sp := s.reg 2#5
    t.pc = s.pc + 66#64 ∧ t.reg 2#5 = sp ∧ t.reg 8#5 = out ∧ t.reg 9#5 = s.reg 9#5 ∧
    t.mem = (copyCoordinates s.mem sp out outputPairs
      |>.write64 (out + 64#64) 1 |>.write64 (out + 72#64) 0
      |>.write64 (out + 80#64) 0 |>.write64 (out + 88#64) 0) := by
  simp (config := {decide := true}) [outputCoordinates, outputPairs, copyCoordinates, outputWord,
    execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.store, Width.load,
    CPU.advance, CPU.write, CPU.put, CPU.reg, BitVec.add_assoc]

set_option maxRecDepth 16000 in
theorem outputCoordinatesSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 474#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents outputCoordinates s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode outputCoordinates s)
      (execute outputCoordinates s) := by
  apply segment (start := 174) (count := 21) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

def successEdge : List Op := [scalar (.addi 10 0 0) 2, scalar (.jump 4#64) 2]

theorem success_decoded :
    (image 199 2).mapM decodeChunk = some successEdge ∧
    (image 202 15).mapM decodeChunk = some (callerLeave 352) := by
  decide +kernel

theorem successEdge_effect (s : CPU) :
    let t := execute successEdge s
    t.pc = s.pc + 6#64 ∧ t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.reg 10#5 = 0#64 := by
  simp (config := {decide := true}) [successEdge, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

attribute [local irreducible] callerLeave reloadedFrame

theorem successReturn_effect (s : CPU) :
    let t := execute (callerLeave 352) (execute successEdge s)
    t.pc = s.mem.read64 (s.reg 2#5 + 352#64) &&& ~~~(1#64) ∧ t.mem = s.mem ∧
    t.reg 10#5 = 0#64 ∧ t.reg 2#5 = s.reg 2#5 + 464#64 ∧
    ∀ slot ∈ frameSlots, t.reg slot.register = s.mem.read64 (frameSlotAddress 352 s slot) := by
  let withStatus := execute successEdge s
  obtain ⟨_, sameMem, sameSp, known⟩ := successEdge_effect s
  refine ⟨(caller_return_pc 352 withStatus).trans ?_, (caller_return_memory 352 withStatus).trans sameMem,
    ?_, (caller_return_stack 352 withStatus).trans ?_, ?_⟩
  · rw [sameMem, sameSp]
  · change (execute (callerLeave 352) withStatus).reg 10#5 = 0#64
    rw [caller_leave_execution]
    change ((reloadedFrame 352 withStatus).advance 2 |>.put 2#5 _).reg 10#5 = 0#64
    rw [reg_put, if_neg (by decide : 10#5 ≠ 0), if_neg (by decide : 10#5 ≠ 2#5),
      reg_advance, reload_keeps_status, known]
  · rw [sameSp]
  · intro slot member
    rw [caller_return_slot _ _ _ member, frameSlotAddress, sameMem, sameSp]
    rfl

set_option maxRecDepth 16000 in
theorem successEdgeSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 552#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode successEdge s)
      (execute successEdge s) := by
  apply segment (start := 199) (count := 2) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro a member
    have empty : dataEvents successEdge s = [] := rfl
    rw [empty] at member
    exact False.elim (List.not_mem_nil member)

set_option maxRecDepth 16000 in
theorem successLeaveSail {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText linkedText base 590 s) (pc : s.pc = base + 558#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (data : ∀ a ∈ dataEvents (callerLeave 352) s,
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    BorrowedSailTrace scope.protected s (observePolyCode (callerLeave 352) s)
      (execute (callerLeave 352) s) := by
  apply segment (start := 202) (count := 15) _ text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · exact data

end Crypto.Ed25519.PointDecode.RISCV64
