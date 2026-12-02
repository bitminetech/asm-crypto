import Proofs.AES128CTR.X86Sbox
import Proofs.AES128CTR.X86BitsliceIO
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (bv_add_sub_add_left)
open Crypto.X86_64 (read64_write64 stack_read_other)

private def sboxRegister (i : Fin 8) : GPR :=
  (#v[GPR.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]).get i

def scratchPlanes (s : Cpu) (offset : Nat) : Planes 64 :=
  fun i => s.mem.readSize .q (laneAddress (s.regs.get .rsp + BitVec.ofNat 64 offset) i)

theorem square_inputs_stack (s : Cpu) : squareInputs s = scratchPlanes s 0 := by
  funext i
  simp only [squareInputs, scratchPlanes, laneAddress, Cpu.readMem, BitVec.add_zero]

private def scratchDisp (offset : Nat) (i : Fin 8) : Val := BitVec.ofNat 64 (offset + 8 * i.val)

private def scratchBytes (disp : Nat) : Nat := if disp = 0 then 4 else if disp < 128 then 5 else 8

private def scratchStore (offset : Nat) (i : Fin 8) : Instr :=
  ⟨.mov .q (.mem (fromReg .rsp (scratchDisp offset i))) (.reg (sboxRegister i)),
    scratchBytes (offset + 8 * i.val)⟩

def storeScratchCode (offset : Nat) : List Instr := (List.finRange 8).map (scratchStore offset)

def storeSites : Vector (Nat × Nat) 13 :=
  #v[(50, 128), (58, 0), (114, 192), (122, 0), (151, 0), (180, 256),
     (188, 0), (244, 0), (273, 0), (302, 0), (331, 0), (360, 0), (416, 0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem store_scratch_bound (site : Fin 13) :
    let (start, offset) := storeSites.get site
    ((sboxInstructions.drop start).take 8).mapM decodeChunk = some (storeScratchCode offset) := by
  fin_cases site <;> decide +kernel

private theorem store_step (s : Cpu) (offset : Nat) (i : Fin 8) (live : s.ms = none) :
    step (scratchStore offset i) s = {s with
      mem := s.mem.writeSize .q (laneAddress (s.regs.get .rsp + BitVec.ofNat 64 offset) i) (squareOutputs s i)
      rip := s.rip + BitVec.ofNat 64 (scratchBytes (offset + 8 * i.val)) } := by
  rw [scratchStore, step_mov_mem_reg .q _ _ live rfl]
  have address (next : Val) : (fromReg .rsp (scratchDisp offset i)).addr s next =
      laneAddress (s.regs.get .rsp + BitVec.ofNat 64 offset) i := by
    simp [scratchDisp, fromReg, Ea.addr, Ea.offset, BitVec.ofNat_add, BitVec.add_assoc, laneAddress]
  have word : s.getReg .q (sboxRegister i) = squareOutputs s i := Value.trunc_q _
  rw [address, word]

private theorem store_list (s : Cpu) (offset : Nat) (indices : List (Fin 8)) (live : s.ms = none) :
    let out := execute (indices.map (scratchStore offset)) s
    out.mem = writeLanes s.mem (s.regs.get .rsp + BitVec.ofNat 64 offset) (squareOutputs s) indices ∧
      out.regs = s.regs ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 ((indices.map fun i => scratchBytes (offset + 8 * i.val)).sum) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, live, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := step (scratchStore offset i) s
    have saved := store_step s offset i live
    have active : next.ms = none := by change (step (scratchStore offset i) s).ms = _; rw [saved]; exact live
    have registers : next.regs = s.regs := by change (step (scratchStore offset i) s).regs = _; rw [saved]
    have words : squareOutputs next = squareOutputs s := by
      unfold squareOutputs
      rw [registers]
    have data : next.mem = s.mem.writeSize .q (laneAddress (s.regs.get .rsp + BitVec.ofNat 64 offset) i)
        (squareOutputs s i) := congrArg Cpu.mem saved
    have cursor : next.rip = s.rip + BitVec.ofNat 64 (scratchBytes (offset + 8 * i.val)) := congrArg Cpu.rip saved
    obtain ⟨mem, regs, status, pc⟩ := ih next active
    simp only [List.map_cons, execute, List.foldl_cons, List.sum_cons]
    refine ⟨?_, regs.trans registers, status, ?_⟩
    · change (execute (tail.map (scratchStore offset)) next).mem = _
      rw [mem, registers, words, data]
      rfl
    · change (execute (tail.map (scratchStore offset)) next).rip = _
      rw [pc, cursor, BitVec.ofNat_add, BitVec.add_assoc]

theorem store_scratch_effect (s : Cpu) (offset : Nat) (live : s.ms = none) :
    let out := execute (storeScratchCode offset) s
    out.mem = writeLanes s.mem (s.regs.get .rsp + BitVec.ofNat 64 offset) (squareOutputs s) (List.finRange 8) ∧
      out.regs = s.regs ∧ out.ms = none ∧
      out.rip = s.rip + BitVec.ofNat 64 (((List.finRange 8).map fun i => scratchBytes (offset + 8 * i.val)).sum) :=
  store_list s offset (List.finRange 8) live

private theorem read_lane_other (m : Mem) (base : Val) (i j : Fin 8) (word : Val) (diff : i ≠ j) :
    (m.writeSize .q (laneAddress base j) word).readSize .q (laneAddress base i) =
      m.readSize .q (laneAddress base i) := by
  apply Mem.readN_congr _ _ _ 8
  intro k hk
  apply store64_outside
  rw [laneAddress, laneAddress, BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_sub_add_left]
  have geometry : ∀ (i j k : Fin 8), i ≠ j →
      8 ≤ (BitVec.ofNat 64 (8 * i.val + k.val) - BitVec.ofNat 64 (8 * j.val)).toNat := by decide +kernel
  exact geometry i j ⟨k, hk⟩ diff

theorem read_lane_written (m : Mem) (base : Val) (words : Planes 64)
    (indices : List (Fin 8)) (i : Fin 8) :
    (writeLanes m base words indices).readSize .q (laneAddress base i) =
      if i ∈ indices then words i else m.readSize .q (laneAddress base i) := by
  induction indices generalizing m with
  | nil => simp [writeLanes]
  | cons j tail ih =>
    simp only [writeLanes, List.foldl_cons]
    change (writeLanes (m.writeSize .q (laneAddress base j) (words j)) base words tail).readSize .q
      (laneAddress base i) = _
    rw [ih]
    by_cases rest : i ∈ tail
    · simp [rest]
    · by_cases same : i = j
      · subst j
        simp [rest, read64_write64]
      · simp [rest, same, read_lane_other _ _ i j _ same]

theorem stored_scratch_planes (s : Cpu) (offset : Nat) (live : s.ms = none) :
    scratchPlanes (execute (storeScratchCode offset) s) offset = squareOutputs s := by
  obtain ⟨memory, registers, _, _⟩ := store_scratch_effect s offset live
  funext i
  unfold scratchPlanes
  rw [memory, registers, read_lane_written, if_pos]
  exact List.mem_finRange i

def workspaceOffset (slot : Fin 5) : Nat := 64 * slot.val

theorem scratch_planes_stable (s : Cpu) (written other : Fin 5) (apart : other ≠ written) (live : s.ms = none) :
    scratchPlanes (execute (storeScratchCode (workspaceOffset written)) s) (workspaceOffset other) =
      scratchPlanes s (workspaceOffset other) := by
  obtain ⟨memory, registers, _, _⟩ := store_scratch_effect s (workspaceOffset written) live
  let base := s.regs.get .rsp
  funext i
  unfold scratchPlanes
  rw [registers, memory]
  have stable (m : Mem) (indices : List (Fin 8)) :
      (writeLanes m (base + BitVec.ofNat 64 (workspaceOffset written)) (squareOutputs s) indices).readSize .q
        (laneAddress (base + BitVec.ofNat 64 (workspaceOffset other)) i) =
      m.readSize .q (laneAddress (base + BitVec.ofNat 64 (workspaceOffset other)) i) := by
    induction indices generalizing m with
    | nil => rfl
    | cons j tail ih =>
      simp only [writeLanes, List.foldl_cons]
      change (writeLanes (m.writeSize .q (laneAddress (base + BitVec.ofNat 64 (workspaceOffset written)) j)
          (squareOutputs s j)) (base + BitVec.ofNat 64 (workspaceOffset written)) (squareOutputs s) tail).readSize .q
        (laneAddress (base + BitVec.ofNat 64 (workspaceOffset other)) i) = _
      rw [ih]
      simp only [laneAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply stack_read_other
      intro b
      have distinct : other.val ≠ written.val := fun e => apart (Fin.ext e)
      have hi := i.isLt
      have hj := j.isLt
      have hb := b.isLt
      have hw := written.isLt
      have hr := other.isLt
      simp only [workspaceOffset, ← BitVec.ofNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  exact stable _ _

theorem store_workspace_span (s : Cpu) (slot : Fin 5) (live : s.ms = none) :
    (execute (storeScratchCode (workspaceOffset slot)) s).rip =
      s.rip + BitVec.ofNat 64 ((#v[39, 40, 64, 64, 64] : Vector Nat 5).get slot) := by
  have lengths : ∀ slot : Fin 5, ((List.finRange 8).map
      (fun i => scratchBytes (workspaceOffset slot + 8 * i.val))).sum =
        (#v[39, 40, 64, 64, 64] : Vector Nat 5).get slot := by decide +kernel
  obtain ⟨_, _, _, cursor⟩ := store_scratch_effect s (workspaceOffset slot) live
  rw [cursor, lengths]

private def zeroPlane (i : Fin 8) : Instr :=
  ⟨.bin .xor .d (.reg (sboxRegister i)) (.reg (sboxRegister i)), 3⟩

private def initMultiplyCount : Instr := ⟨.mov .d (.reg .rcx) (.imm 7#64), 5⟩

def multiplyPrep : List Instr := (List.finRange 8).map zeroPlane ++ [initMultiplyCount]

set_option maxRecDepth 8192 in
theorem multiply_prep_bound (site : Fin 4) :
    let start := (#v[66, 196, 368, 424] : Vector Nat 4).get site
    ((sboxInstructions.drop start).take 9).mapM decodeChunk = some multiplyPrep := by
  fin_cases site <;> decide +kernel

private theorem zero_plane_effect (s : Cpu) (i : Fin 8) (live : s.ms = none) :
    let out := step (zeroPlane i) s
    out.regs = s.regs.set (sboxRegister i) 0#64 ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 3#64 := by
  dsimp only
  rw [zeroPlane, step_xor_reg_reg .d _ _ live]
  simp only [BitVec.xor_self, live, and_self]
  exact ⟨rfl, trivial⟩

private theorem plane_reg_injective : Function.Injective sboxRegister := by
  have check : ∀ i j : Fin 8, sboxRegister i = sboxRegister j → i = j := by decide +kernel
  exact check

private theorem zero_planes_effect (s : Cpu) (indices : List (Fin 8)) (live : s.ms = none) :
    let out := execute (indices.map zeroPlane) s
    (∀ i, squareOutputs out i = if i ∈ indices then 0#64 else squareOutputs s i) ∧
    (∀ r, (∀ i : Fin 8, r ≠ sboxRegister i) → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + BitVec.ofNat 64 (3 * indices.length) := by
  induction indices generalizing s with
  | nil => simp [execute, live]
  | cons i tail ih =>
    let next := step (zeroPlane i) s
    obtain ⟨regs, mem, active, cursor⟩ := zero_plane_effect s i live
    change next.regs = _ at regs
    obtain ⟨words, kept, data, running, pc⟩ := ih next active
    simp only [List.map_cons, execute, List.foldl_cons]
    refine ⟨?_, ?_, data.trans mem, running, ?_⟩
    · intro j
      change squareOutputs (execute (tail.map zeroPlane) next) j = _
      rw [words]
      by_cases rest : j ∈ tail
      · simp [rest]
      · by_cases same : j = i
        · subst j
          change (if i ∈ tail then 0#64 else next.regs.get (sboxRegister i)) =
            (if i ∈ i :: tail then 0#64 else s.regs.get (sboxRegister i))
          simp [rest, regs]
        · have different : sboxRegister i ≠ sboxRegister j := fun e => same (plane_reg_injective e.symm)
          change (if j ∈ tail then 0#64 else next.regs.get (sboxRegister j)) =
            (if j ∈ i :: tail then 0#64 else s.regs.get (sboxRegister j))
          simp [rest, same, regs, Regs.get_set_ne _ _ _ _ different]
    · intro r outside
      apply (kept r outside).trans
      change next.regs.get r = _
      rw [regs, Regs.get_set_ne _ _ _ _ (Ne.symm (outside i))]
    · change (execute (tail.map zeroPlane) next).rip = _
      change next.rip = _ at cursor
      rw [pc, cursor, List.length_cons, Nat.mul_succ, Nat.add_comm (3 * tail.length),
        BitVec.ofNat_add, BitVec.add_assoc]

private theorem init_count_effect (s : Cpu) (live : s.ms = none) :
    step initMultiplyCount s =
      {s with regs := s.regs.set .rcx 7#64, rip := s.rip + 5#64} := by
  rw [initMultiplyCount, step_mov_reg_imm .d .rcx _ live]
  rfl

theorem multiply_prep_effect (s : Cpu) (live : s.ms = none) :
    let out := execute multiplyPrep s
    squareOutputs out = (fun _ => 0) ∧ out.regs.get .rcx = 7#64 ∧ out.mem = s.mem ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rdi ∧ out.ms = none ∧
      out.rip = s.rip + 29#64 := by
  let zeroed := execute ((List.finRange 8).map zeroPlane) s
  obtain ⟨words, kept, mem, active, pc⟩ := zero_planes_effect s (List.finRange 8) live
  have effect : execute multiplyPrep s =
      {zeroed with regs := zeroed.regs.set .rcx 7#64, rip := zeroed.rip + 5#64} := by
    simp only [multiplyPrep, execute, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact init_count_effect zeroed active
  dsimp only
  rw [effect]
  refine ⟨?_, Regs.get_set_same zeroed.regs .rcx 7#64, mem, ?_, ?_, active, ?_⟩
  · funext i
    have different : ∀ i : Fin 8, GPR.rcx ≠ sboxRegister i := by decide +kernel
    change (zeroed.regs.set .rcx 7#64).get (sboxRegister i) = _
    rw [Regs.get_set_ne _ _ _ _ (different i)]
    exact (words i).trans (if_pos (List.mem_finRange i))
  · change (zeroed.regs.set .rcx 7#64).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact kept .rsp (by decide +kernel)
  · change (zeroed.regs.set .rcx 7#64).get .rdi = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact kept .rdi (by decide +kernel)
  · change zeroed.rip + 5#64 = _
    rw [pc, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.X86_64
