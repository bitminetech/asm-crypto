import Proofs.Secp256k1Sign.SeedPlacement
import Proofs.Secp256k1Sign.ARMSeedScalars
import Proofs.Secp256k1Sign.ARMConstants

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open ECDH.ARM64 (Reads run_append)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runDecoded decodedEvents

open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.PointLoad.ARM64 (limbs)

structure Material (s t : State) : Prop where
  placed : SeedPlacement s.mem t.mem (s.sp) (s.readReg64 .x19)
    (limbs s).value (digestAt s.mem (s.readReg64 .x20))
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 140#64
  live : t.status = .Running
  output : t.readReg64 .x21 = s.readReg64 .x21
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem material_placed {s a b c t : State}
    (apart : ClearOfLocals (s.readReg64 .x19) (s.sp))
    (prep : ScalarsPrepared s a) (pad : SeedPadded a b) (emit : SeedWrite.Written b c)
    (copy : KeyCopied c t) :
    Material s t := by
  have bs := pad.stack.trans prep.stack
  have cs := emit.stack.trans bs
  have padReg (i : BitVec 5) : b.readReg64 (.gpr i) = a.readReg64 (.gpr i) := by
    simp [State.readReg64,pad.regs]
  have key : c.readReg64 .x19 = s.readReg64 .x19 := emit.key.trans ((padReg 19).trans prep.key)
  have eq : limbs b = limbs a := by simp [limbs,State.readReg64,pad.regs]
  have last : Relocated c.mem t.mem (s.readReg64 .x19) (s.sp + 121#64) := by
    rw [copy.memory,key,cs]
    exact relocate_words _ _ _
  have written : Emitted b.mem c.mem (s.sp + 153#64) (limbs b) := by
    rw [emit.memory,SeedWrite.target,bs]
    exact emitted_words _ _ _
  constructor
  · apply place_seed (fixed := true) apart prep.slots _ _ written last
    · rw [pad.memory,prep.stack];rfl
    · rw [eq];exact prep.words
  · exact copy.stack.trans cs
  · simp [copy.pc,pad.pc,emit.pc,prep.pc,BitVec.add_assoc]
  · exact copy.live.trans (emit.live.trans (pad.live.trans prep.live))
  · exact (copy.saved 21 (by decide)).trans (emit.output.trans ((padReg 21).trans prep.output))
  · exact (copy.saved 26 (by decide)).trans (emit.orderPtr.trans ((padReg 26).trans prep.pool))
  · exact (copy.saved 18 (by decide)).trans (emit.platform.trans ((padReg 18).trans prep.platform))

def scalarState (s : State) := runDecoded seedScalarSetup s
def secondState (s : State) := runDecoded seedPad (scalarState s)
def thirdState (s : State) := runDecoded SeedWrite.emit (secondState s)
def materialState (s : State) := runDecoded copyKey (thirdState s)
def initialState (s : State) := runDecoded constantsCode (materialState s)

structure SeedInputs (s : State) : Prop where
  key : ClearOfLocals (s.readReg64 .x19) (s.sp)
  hash : ClearOfLocals (s.readReg64 .x20) (s.sp)
  digest : DigestReady (runDecoded (storeWords 424) s)
  secret : WriteBlock s.mem (s.sp + 424#64)
  reduced : WriteBlock (runDecoded (storeWords 424) s).mem (s.sp + 456#64)
  align : (scalarState s).spAligned = true
  pad : (scalarState s).mem.canWrite ((scalarState s).sp + 184#64) 8 = true
  encoded : WriteBlock (secondState s).mem (SeedWrite.target (secondState s))
  source : Reads (thirdState s).mem ((thirdState s).readReg64 .x19)
  dest : WriteBlock (thirdState s).mem ((thirdState s).sp + 121#64)

theorem SeedInputs.scalars {s : State} (h : SeedInputs s) :
    ScalarsPrepared s (scalarState s) := by
  apply scalar_setup_effect h.secret h.reduced h.digest
  intro i
  have := h.hash i
  bv_omega

theorem material_effect {s : State} (h : SeedInputs s) :
    Material s (materialState s) := by
  have pad : SeedPadded (scalarState s) (secondState s) := pad_effect _ h.align h.pad
  have emit : SeedWrite.Written (secondState s) (thirdState s) := SeedWrite.emit_effect _ h.encoded
  exact material_placed h.key h.scalars pad emit (key_copy_effect _ h.source h.dest)

structure Initialized (base : BitVec 64) (s t : State) : Prop where
  frame : SigningFrame t.mem (s.sp) (limbs s).value (hashed s)
  nonce : MacState t.mem (s.sp) k0 v0
    (seedMaterial (digestAt s.mem (s.readReg64 .x19)) (digestAt s.mem (s.readReg64 .x20)))
  zero : t.mem.read8 (s.sp + 120#64) = 0#8
  outside : ∀ q, 1000 ≤ (q - s.sp).toNat → t.mem.cells q = s.mem.cells q
  perm : t.mem.perm = s.mem.perm
  stack : t.sp = s.sp
  pc : t.pc = base + 452#64
  live : t.status = .Running
  output : t.readReg64 .x21 = s.readReg64 .x21
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem initialize_signer {s : State} {base : BitVec 64} (h : SeedInputs s)
    (pc : s.pc = base + 124#64)
    (pool : s.readReg64 .x26 = primePool base + 104#64)
    (apart : TableApart (s.sp) (primePool base))
    (table : SourceTable s.mem (primePool base))
    (access : ConstantAccess (materialState s)) :
    Initialized base s (initialState s) := by
  have e := material_effect h
  have c : ConstantsReady base (materialState s) (initialState s) :=
    constants_effect (by rw [e.pc,pc,BitVec.add_assoc];rfl) (e.pool.trans pool)
      access
  obtain ⟨n,loads,mem⟩ := c.loads
  rw [e.stack] at loads mem
  obtain ⟨frame,nonce,zero,perm,outside⟩ := e.placed.ready apart table loads true mem
  exact ⟨frame,nonce,zero rfl,outside,perm,c.stack.trans e.stack,c.pc,c.live,
    c.output.trans e.output,c.pool.trans e.pool,c.platform.trans e.platform⟩

end Crypto.Secp256k1.Sign.ARM64
