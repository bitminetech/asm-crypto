import Proofs.KzgRootsOfUnity.Qualified.RISCVEnter
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access)

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (runCode a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => exact congrArg (List.cons _) (ih (op.step s))

theorem observations_core (ops : List Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    observations (ops.map Op.core) s = Crypto.X25519.Invert.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact congrArg (List.cons _) (ih (op.step s))

open Crypto.Kzg.FrPow.RISCV64 (frame framed reserveStack saveRegisters reserved_effect stackBase saved allocation)

theorem frame_events (slots : List (Crypto.RISCV64.Reg × Nat)) {s t : CPU}
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations ((saveRegisters 80 slots).map Op.core) s =
      observations ((saveRegisters 80 slots).map Op.core) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons h r ih =>
    obtain ⟨reg, i⟩ := h
    let save := scalar (.store .double reg 2 (BitVec.ofNat 64 (80 + 8 * i))) 2
    change ([Access.fetch s.pc 2, .write (s.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i)) .double] ::
      observations ((saveRegisters 80 r).map Op.core) (save.step s)) =
      ([Access.fetch t.pc 2, .write (t.reg 2#5 + BitVec.ofNat 64 (80 + 8 * i)) .double] ::
      observations ((saveRegisters 80 r).map Op.core) (save.step t))
    have nextPC (u : CPU) : (save.step u).pc = u.pc + 2#64 := rfl
    have nextSP (u : CPU) : (save.step u).reg 2#5 = u.reg 2#5 := rfl
    have rest := ih (s := save.step s) (t := save.step t)
      ((nextPC s).trans ((congrArg (· + 2#64) pc).trans (nextPC t).symm))
      ((nextSP s).trans (sp.trans (nextSP t).symm))
    rw [pc, sp, rest]

theorem entry_events_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5)
    (input : s.reg 10#5 = t.reg 10#5) : observations (enter ++ logInit) s = observations (enter ++ logInit) t := by
  have frames : observations ((frame 80).map Op.core) s = observations ((frame 80).map Op.core) t := by
    change [Access.fetch s.pc 2] ::
        observations ((saveRegisters 80 saved.zipIdx).map Op.core) ((reserveStack 80).step s) =
      [Access.fetch t.pc 2] ::
        observations ((saveRegisters 80 saved.zipIdx).map Op.core) ((reserveStack 80).step t)
    have place : ((reserveStack 80).step s).pc = ((reserveStack 80).step t).pc := by
      rw [reserved_effect, reserved_effect, pc]
    have st : ((reserveStack 80).step s).reg 2#5 = ((reserveStack 80).step t).reg 2#5 := by
      rw [reserved_effect, reserved_effect]
      change (s.put 2#5 (stackBase 80 s)).reg 2#5 = (t.put 2#5 (stackBase 80 t)).reg 2#5
      simp [Crypto.RISCV64.reg_put, stackBase, stack]
    rw [pc, frame_events _ place st]
  have frame_run (u : CPU) : runCode ((frame 80).map Op.core) u = framed 80 u := by
    have lift (ops : List Crypto.X25519.Invert.RISCV64.Op) (v : CPU) :
        runCode (ops.map Op.core) v = Crypto.Kzg.FrPow.RISCV64.run ops v := by
      induction ops generalizing v with
      | nil => rfl
      | cons op tail ih => exact ih (op.step v)
    rw [lift, Crypto.Kzg.FrPow.RISCV64.frame_effect]
  let args := [move 9 11, scalar (.load .double 18 10 0) 4] ++ logInit
  have shape : enter ++ logInit = (frame 80).map Op.core ++ args := by
    unfold enter args; rw [List.append_assoc]
  rw [shape, observations_append _ _ s, observations_append _ _ t, frames, frame_run, frame_run]
  have tail (f : CPU) : observations args f =
        [[Access.fetch f.pc 2],
          [.fetch (f.pc + 2#64) 4, .read (f.reg 10#5) .double],
          [.fetch (f.pc + 6#64) 2], [.fetch (f.pc + 8#64) 2]] := by
    simp (config := {decide := true}) [args, logInit, move, observations, Op.accesses, Op.step, scalar,
      Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
    all_goals rfl
  rw [tail, tail]
  have frameInput (u : CPU) : (framed 80 u).reg 10#5 = u.reg 10#5 := by
    change (u.put 2#5 (stackBase 80 u)).reg 10#5 = u.reg 10#5
    simp [Crypto.RISCV64.reg_put]
  change _ ++ [[Access.fetch (s.pc + 28#64) 2], _, _, _] =
    _ ++ [[Access.fetch (t.pc + 28#64) 2], _, _, _]
  rw [frameInput, frameInput, pc]
  simp only [framed, pc, input]

def setupFetches (base : Addr) (sites : List (Nat × Nat)) : List (List Access) :=
  sites.map (fun (off, bytes) => [.fetch (base + BitVec.ofNat 64 off) bytes])

def exponentReads (base : Addr) : List (List Access) :=
  (List.range 4).map (fun i =>
    [.fetch (base + BitVec.ofNat 64 (0x42 + 4 * i)) 4,
      .read (exponentAddress base + BitVec.ofNat 64 (8 * i)) .double])

def exponentWrites (base sp : Addr) : List (List Access) :=
  (List.range 4).map (fun i =>
    [.fetch (base + BitVec.ofNat 64 (0x7a + 2 * i)) 2,
      .write (sp + BitVec.ofNat 64 (8 * i)) .double])

def exponentHeadEvents (base : Addr) := setupFetches base [(0x32, 4), (0x36, 4), (0x3a, 4), (0x3e, 4)]

def exponentShiftEvents (base : Addr) := setupFetches base ((List.range 10).map (fun i => (0x52 + 4 * i, 4)))

def generatorCallEvents (base sp : Addr) : List (List Access) :=
  [[.fetch (base + 0x82#64) 2],
   [.fetch (base + 0x84#64) 2, .write (sp + 64#64) .double],
   [.fetch (base + 0x86#64) 2], [.fetch (base + 0x88#64) 2], [.fetch (base + 0x8a#64) 4]]

private theorem fetch_placement (pc base : Addr) (i j : Nat) (place : pc = base + BitVec.ofNat 64 i) :
    pc + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [place, BitVec.ofNat_add, BitVec.add_assoc]

theorem exponent_head_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x32#64) :
    observations (exponentLoads.take 4) s = exponentHeadEvents base := by
  change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 4], [.fetch (s.pc + 4#64 + 4#64) 4],
    [.fetch (s.pc + 4#64 + 4#64 + 4#64) 4]] = _
  simp only [pc, BitVec.add_assoc]
  rfl

private theorem fold_read_events (s : CPU) :
    observations (exponentLoads.drop 4) s =
      (List.range 4).map (fun i => [Access.fetch (s.pc + BitVec.ofNat 64 (4 * i)) 4,
        .read (s.reg 7#5 + BitVec.ofNat 64 (8 * i)) .double]) := by
  simp (config := {decide := true}) [exponentLoads, observations, Op.accesses, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, BitVec.add_assoc, List.range_succ]
  all_goals rfl

theorem exponent_read_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x42#64)
    (ptr : s.reg 7#5 = exponentAddress base) :
    observations (exponentLoads.drop 4) s = exponentReads base := by
  rw [fold_read_events, exponentReads, ptr]
  apply List.map_congr_left
  intro i _
  rw [fetch_placement _ _ 0x42 _ pc]

private theorem fold_store_events (s : CPU) :
    observations exponentStores s =
      (List.range 4).map (fun i => [Access.fetch (s.pc + BitVec.ofNat 64 (2 * i)) 2,
        .write (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double]) := by
  simp (config := {decide := true}) [exponentStores, observations, Op.accesses, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, BitVec.add_assoc, List.range_succ]
  all_goals rfl

theorem exponent_write_events {s : CPU} {base sp : Addr} (pc : s.pc = base + 0x7a#64)
    (ptr : s.reg 2#5 = sp) : observations exponentStores s = exponentWrites base sp := by
  rw [fold_store_events, exponentWrites, ptr]
  apply List.map_congr_left
  intro i _
  rw [fetch_placement _ _ 0x7a _ pc]

theorem shift_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x52#64) :
    observations exponentShift s = exponentShiftEvents base := by
  have shape : observations exponentShift s = (List.range 10).map (fun i => [Access.fetch (s.pc + BitVec.ofNat 64 (4 * i)) 4]) := by
    simp (config := {decide := true}) [exponentShift, cross, observations, Op.accesses, Op.step, scalar,
      Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, BitVec.add_assoc, List.range_succ]
    all_goals rfl
  rw [shape]
  simp only [exponentShiftEvents, setupFetches, List.map_map]
  apply List.map_congr_left
  intro i _
  rw [fetch_placement _ _ 0x52 _ pc]
  rfl

theorem generator_call_events {s : CPU} {base sp : Addr} (pc : s.pc = base + 0x82#64)
    (stack : s.reg 2#5 = sp) :
    observations generatorCall s = generatorCallEvents base sp := by
  simp (config := {decide := true}) [generatorCall, prepareGenerator, move, observations, Op.accesses, Op.step, scalar, nearCall,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, generatorCallEvents, pc, stack, BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
