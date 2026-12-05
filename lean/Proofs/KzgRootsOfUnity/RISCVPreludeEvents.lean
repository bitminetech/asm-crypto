import Proofs.KzgRootsOfUnity.RISCVEnter
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Kzg.FrInverse.RISCV64 (frame framed entered_frame_observations entered_frame_matches)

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

def entryEvents (pc sp : Addr) : List (List Access) :=
  Crypto.HMACSHA256.RISCV64.prologueEvents .entry pc sp ++
    [[.fetch (pc + 28#64) 2], [.fetch (pc + 30#64) 2],
     [.fetch (pc + 32#64) 2], [.fetch (pc + 34#64) 2]]

theorem entry_events (s : CPU) :
    observations (enter ++ logInit) s = entryEvents s.pc (s.reg 2#5) := by
  rw [enter, List.append_assoc, observations_append, observations_core, (entered_frame_observations s).2]
  unfold entryEvents
  have framePc : (runCode ((frame 64).map Op.core) s).pc = s.pc + 28#64 := by
    have lift (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
        runCode (ops.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run ops u := by
      induction ops generalizing u with
      | nil => rfl
      | cons op tail ih => exact ih (op.step u)
    rw [lift, show Crypto.Kzg.FrInverse.RISCV64.run (frame 64) s = framed 64 s from
      Crypto.Kzg.FrInverse.RISCV64.frame_effect 64 s, (entered_frame_matches s).2,
      Crypto.HMACSHA256.RISCV64.enteredFrame_pc]
  have tail (t : CPU) (pc : t.pc = s.pc + 28#64) :
      observations ([move 9 10, move 18 11] ++ logInit) t =
        [[Access.fetch (s.pc + 28#64) 2], [.fetch (s.pc + 30#64) 2],
          [.fetch (s.pc + 32#64) 2], [.fetch (s.pc + 34#64) 2]] := by
    change [[Access.fetch t.pc 2], [.fetch (t.pc + 2#64) 2],
      [.fetch (t.pc + 2#64 + 2#64) 2], [.fetch (t.pc + 2#64 + 2#64 + 2#64) 2]] = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  rw [tail _ framePc]

def fetches (base : Addr) (sites : List (Nat × Nat)) : List (List Access) :=
  sites.map (fun (off, bytes) => [.fetch (base + BitVec.ofNat 64 off) bytes])

def exponentReads (base : Addr) : List (List Access) :=
  (List.range 4).map (fun i =>
    [.fetch (base + BitVec.ofNat 64 (0x40 + 4 * i)) 4,
      .read (exponentAddress base + BitVec.ofNat 64 (8 * i)) .double])

def exponentWrites (base sp : Addr) : List (List Access) :=
  (List.range 4).map (fun i =>
    [.fetch (base + BitVec.ofNat 64 (0x78 + 2 * i)) 2,
      .write (sp + BitVec.ofNat 64 (8 * i)) .double])

def exponentHeadEvents (base : Addr) := fetches base [(0x30, 4), (0x34, 4), (0x38, 4), (0x3c, 4)]

def exponentShiftEvents (base : Addr) := fetches base ((List.range 10).map (fun i => (0x50 + 4 * i, 4)))

def generatorCallEvents (base : Addr) := fetches base [(0x80, 2), (0x82, 2), (0x84, 4)]

private theorem fetch_placement (pc base : Addr) (i j : Nat) (place : pc = base + BitVec.ofNat 64 i) :
    pc + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i + j) := by
  rw [place, BitVec.ofNat_add, BitVec.add_assoc]

theorem exponent_head_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x30#64) :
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

theorem exponent_read_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x40#64)
    (ptr : s.reg 7#5 = exponentAddress base) :
    observations (exponentLoads.drop 4) s = exponentReads base := by
  rw [fold_read_events, exponentReads, ptr]
  apply List.map_congr_left
  intro i _
  rw [fetch_placement _ _ 0x40 _ pc]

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

theorem exponent_write_events {s : CPU} {base sp : Addr} (pc : s.pc = base + 0x78#64)
    (ptr : s.reg 2#5 = sp) : observations exponentStores s = exponentWrites base sp := by
  rw [fold_store_events, exponentWrites, ptr]
  apply List.map_congr_left
  intro i _
  rw [fetch_placement _ _ 0x78 _ pc]

theorem shift_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x50#64) :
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
  simp only [exponentShiftEvents, fetches, List.map_map]
  apply List.map_congr_left
  intro i _
  rw [fetch_placement _ _ 0x50 _ pc]
  rfl

theorem generator_call_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x80#64) :
    observations (prepareGenerator ++ [nearCall riscvFromU64Delta riscvFromU64Call]) s = generatorCallEvents base := by
  change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64) 4]] = _
  simp only [pc, BitVec.add_assoc]
  rfl

end Crypto.Kzg.RootsOfUnity.RISCV64
