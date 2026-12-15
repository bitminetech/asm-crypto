import Proofs.Secp256k1PointAffine.RISCVSavedFrame
import Proofs.Secp256k1PointAffine.RISCVPowerInvocation
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlot_index)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (Op execute scalar CodeGrants
  DataGrants dataEvents dataEvents_append data_grants_of_events aligned_add)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct Readable Writable codeRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 18500
set_option maxHeartbeats 7500000

def inputBuffer (s : CPU) : Region := ⟨s.reg 10, 96⟩
def outputBuffer (s : CPU) : Region := ⟨s.reg 11, 64⟩
def stackBuffer (s : CPU) : Region := stackRegion (s.reg 2) 400
def modulusTable (base : Addr) : Region := ⟨base + 0x7a8#64, 104⟩
def exponentTable (base : Addr) : Region := ⟨base + 0x8f8#64, 32⟩
def zArea (s : CPU) : Region := regionSlice (inputBuffer s) 64 32

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  stackAvailable : 400 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  input : Readable s.mem (inputBuffer s)
  output : Writable s.mem (outputBuffer s)
  outputRead : Readable s.mem (outputBuffer s)
  stackRead : Readable s.mem (stackBuffer s)
  stackWrite : Writable s.mem (stackBuffer s)
  table : Readable s.mem (modulusTable base)
  exp : Readable s.mem (exponentTable base)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackTable : (stackBuffer s).Disjoint (modulusTable base)
  stackExponent : (stackBuffer s).Disjoint (exponentTable base)
  outputTable : (outputBuffer s).Disjoint (modulusTable base)
  outputExponent : (outputBuffer s).Disjoint (exponentTable base)
  separated : (outputBuffer s).Disjoint (inputBuffer s)
  code : Loaded (imagesAt base) s.mem
  wrapperExec : CodeGrants ((imagesAt base).bytes .wrapper) base s
  codeExtent : ∀ r, (codeRegion (powerBase base) r).Valid
  codeAligned : ∀ r, ((powerImages base).address r).toNat % 2 = 0
  codeExec : ∀ r, s.mem.canExec (codeRegion (powerBase base) r).base (codeRegion (powerBase base) r).bytes = true
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = PointAffine.exponent
  canonical : ∀ i : Fin 3, (readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val))).value < prime

theorem native_lift_execute (ops : List Op) (s : CPU) :
    Crypto.X25519.Invert.RISCV64.execute (ops.map liftProduct) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

theorem native_lift_grants (ops : List Op) (s : CPU) (g : DataGrants ops s) :
    Crypto.X25519.Invert.RISCV64.DataGrants (ops.map liftProduct) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨g.1, ih _ g.2⟩

private theorem save_events (s : CPU) :
    dataEvents (callerEnter 96 ++ savePointers) s =
      frameSlots.map fun slot => Access.write (s.reg 2 - 160#64 + savedOffset 96 slot) .double := by
  have spill (slots : List FrameSlot) (t : CPU) :
      dataEvents (slots.map (fun slot => scalar (.store .double slot.register 2#5 (savedOffset 96 slot)) 2)) t =
        slots.map (fun slot => Access.write (t.reg 2 + savedOffset 96 slot) .double) := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot tail ih =>
      let op := scalar (.store .double slot.register 2#5 (savedOffset 96 slot)) 2
      change Access.write (t.reg 2 + savedOffset 96 slot) .double :: dataEvents _ (op.step t) = _
      rw [ih]
      rfl
  rw [dataEvents_append, show (∀ t, dataEvents savePointers t = []) from fun _ => rfl, List.append_nil]
  change dataEvents _ ((scalar (.addi 2 2 (-160#64)) 2).step s) = _
  rw [spill]
  have sp : ((scalar (.addi 2 2 (-160#64)) 2).step s).reg 2 = s.reg 2 - 160#64 := by
    change ((s.advance 2).put 2 (s.reg 2 + (-160#64))).reg 2 = _
    simp only [reg_put, BitVec.sub_eq_add_neg]
    rfl
  rw [sp]

private theorem ordinary_one_events (s : CPU) :
    dataEvents initializeOne s =
      [32, 40, 48, 56].map fun off : Nat => Access.write (s.reg 2#5 + BitVec.ofNat 64 off) .double := by
  simp (config := {decide := true}) [initializeOne, dataEvents, Op.accesses, Op.step, scalar,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, reg_put]

theorem Invocation.stack_store {base : Addr} {s t : CPU} (c : Invocation base s)
    (permissions : ∀ p, (stackBuffer s).Contains p → t.mem.canWrite p 1 = true)
    (off : Nat) (fits : off + 8 ≤ 400) (aligned : off % 8 = 0) :
    (Access.write ((stackBuffer s).base + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  have offMod : (BitVec.ofNat 64 off).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  have writes := caller_region_write _ _ c.stackWrite.extent permissions off 8 fits
  have addr := aligned_add _ _ c.stackWrite.aligned offMod
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, addr, beq_self_eq_true, Bool.true_and]
  exact writes

theorem Invocation.save_grants {base : Addr} {s : CPU} (c : Invocation base s) : DataGrants (callerEnter 96 ++ savePointers) s := by
  apply data_grants_of_events
  rw [save_events]
  intro access hit
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp hit
  have small : ∀ slot ∈ frameSlots, slot.index < 7 := by decide +kernel
  have off : s.reg 2 - 160#64 + savedOffset 96 slot =
      (stackBuffer s).base + BitVec.ofNat 64 (336 + 8 * slot.index) := by
    change _ = s.reg 2 - 400#64 + BitVec.ofNat 64 (336 + 8 * slot.index)
    unfold savedOffset
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    have const : s.reg 2 - 160#64 + BitVec.ofNat 64 96 = s.reg 2 - 400#64 + BitVec.ofNat 64 336 := by bv_omega
    rw [← BitVec.add_assoc, ← BitVec.add_assoc, const]
  rw [off]
  exact c.stack_store c.stackWrite.bytes _ (by have := small slot member; omega) (by omega)

theorem Invocation.seed_grants {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants initializeOne (openFrame s) := by
  apply data_grants_of_events
  rw [ordinary_one_events]
  intro access hit
  obtain ⟨off, member, rfl⟩ := List.mem_map.mp hit
  have sp := (open_frame_effect s).stack
  have storeAddress : (openFrame s).reg 2#5 + BitVec.ofNat 64 off =
      (stackBuffer s).base + BitVec.ofNat 64 (240 + off) := by
    rw [show (openFrame s).reg 2#5 = s.reg 2#5 - 160#64 from sp]
    change _ = s.reg 2#5 - 400#64 + BitVec.ofNat 64 (240 + off)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    bv_omega
  rw [storeAddress]
  have permissions (p : Addr) (inside : (stackBuffer s).Contains p) : (openFrame s).mem.canWrite p 1 = true :=
    (Crypto.Poly1305.RISCV64.execute_grants (callerEnter 96 ++ savePointers) s p 1).1.trans
      (c.stackWrite.bytes p inside)
  have valid : ∀ n ∈ [32, 40, 48, 56], 240 + n + 8 ≤ 400 ∧ (240 + n) % 8 = 0 := by decide +kernel
  exact c.stack_store permissions _ (valid _ member).1 (valid _ member).2

def powerEntry (s : CPU) : CPU := enteredPower (seedFrame (openFrame s))

def entryEvents (s : CPU) : List (List Access) :=
  (observations ((callerEnter 96 ++ savePointers).map liftProduct) s ++
    observations (initializeOne.map liftProduct) (openFrame s)) ++ powerEntryEvents (seedFrame (openFrame s))

theorem Invocation.enter_power {base : Addr} {s : CPU} (c : Invocation base s) :
    Replay (imagesAt base) s (entryEvents s) (powerEntry s) ∧
      Opened s (openFrame s) ∧ Seeded (openFrame s) (seedFrame (openFrame s)) ∧
      PowerEntry base (seedFrame (openFrame s)) (powerEntry s) := by
  have opening := open_frame_effect s
  have seeded := seed_frame_effect (openFrame s)
  have codeChecked := (frame_checked (base := base)).1
  rw [show enter = callerEnter 96 by rfl] at codeChecked
  have first := fragment_replay codeChecked (by simpa using c.pc) c.code c.wrapperExec (native_lift_grants _ _ c.save_grants)
  rw [native_lift_execute] at first
  have opened : Replay (imagesAt base) s _ (openFrame s) := first
  have middlePC : (openFrame s).pc = base + BitVec.ofNat 64 28 := by rw [opening.pc, c.pc]
  have seed := fragment_replay (frame_checked (base := base)).2.1 middlePC (opened.keeps_code c.code)
    (opened.keeps_exec c.wrapperExec) (native_lift_grants _ _ c.seed_grants)
  rw [native_lift_execute] at seed
  have firstTwo := opened.append seed
  have argsPC : (seedFrame (openFrame s)).pc = base + 38#64 := by
    rw [seeded.pc, middlePC, BitVec.add_assoc]
    rfl
  obtain ⟨child, actual⟩ := PointAffine.RISCV64.enter_power _ argsPC (firstTwo.keeps_code c.code)
    (firstTwo.keeps_exec c.wrapperExec)
  exact ⟨firstTwo.append child, opening, seeded, actual⟩

end Crypto.Secp256k1.PointAffine.RISCV64
