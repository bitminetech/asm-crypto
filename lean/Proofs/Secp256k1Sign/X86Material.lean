import Proofs.Secp256k1Sign.SeedPlacement
import Proofs.Secp256k1Sign.X86SeedScalars
import Proofs.Secp256k1Sign.X86Constants

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps parentTrace

open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.PointLoad.X86_64 (limbs)

structure Material (s t : Cpu) : Prop where
  placed : SeedPlacement (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) (s.regs.get .r12)
    (limbs s).value (digestAt (byteView s.mem) (s.regs.get .rsi))
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 248#64
  live : t.ms = none
  output : t.regs.get .r14 = s.regs.get .r14
  pool : t.regs.get .r15 = s.regs.get .r15

theorem material_placed {s a b c t : Cpu}
    (apart : ClearOfLocals (s.regs.get .r12) (s.regs.get .rsp))
    (prep : ScalarsPrepared s a) (pad : SeedPadded a b) (emit : SeedWrite.Written b c)
    (copy : KeyCopied c t) :
    Material s t := by
  have bs := pad.stack.trans prep.stack
  have cs := (emit.saved .rsp (by decide)).trans bs
  have key : c.regs.get .r12 = s.regs.get .r12 :=
    (emit.saved .r12 (by decide)).trans ((pad.saved .r12 (by decide)).trans prep.key)
  have eq : limbs b = limbs a := by
    unfold limbs
    rw [pad.saved .r8 (by decide),pad.saved .r9 (by decide),pad.saved .r10 (by decide),pad.saved .r11 (by decide)]
  have last : Relocated (byteView c.mem) (byteView t.mem) (s.regs.get .r12) (s.regs.get .rsp + 121#64) := by
    have clear : Separate32 (s.regs.get .r12) (s.regs.get .rsp + 121#64) := by
      intro i
      have := apart i
      bv_omega
    rw [copy.memory,key,cs,stream32_eq _ _ _ clear 4 (by decide)]
    exact relocate_words _ _ _
  have written : Emitted (byteView b.mem) (byteView c.mem) (s.regs.get .rsp + 153#64) (limbs b) := by
    rw [emit.memory,SeedWrite.target,bs]
    exact emitted_words _ _ _
  constructor
  · apply place_seed (fixed := true) apart prep.slots _ _ written last
    · rw [pad.memory,prep.stack];rfl
    · rw [eq];exact prep.words
  · exact copy.stack.trans cs
  · simp [copy.pc,pad.pc,emit.pc,prep.pc,BitVec.add_assoc]
  · exact copy.live
  · rw [copy.saved .r14 (by decide),emit.saved .r14 (by decide),pad.saved .r14 (by decide),prep.output]
  · rw [copy.saved .r15 (by decide),emit.saved .r15 (by decide),pad.saved .r15 (by decide),prep.pool]

def scalarState (s : Cpu) := runOps seedScalarSetup s
def secondState (s : Cpu) := runOps seedPad (scalarState s)
def thirdState (s : Cpu) := runOps SeedWrite.emit (secondState s)
def materialState (s : Cpu) := runOps copyKey (thirdState s)
def initialState (s : Cpu) := runOps constantsCode (materialState s)

structure SeedInputs (s : Cpu) : Prop where
  key : ClearOfLocals (s.regs.get .r12) (s.regs.get .rsp)
  hash : ClearOfLocals (s.regs.get .rsi) (s.regs.get .rsp)
  digest : DigestReady (runOps (storeWords 424) s)
  live : s.ms = none

theorem SeedInputs.scalars {s : Cpu} (h : SeedInputs s) :
    ScalarsPrepared s (scalarState s) := by
  apply scalar_setup_effect h.live h.digest
  intro i
  have := h.hash i
  bv_omega

theorem material_effect {s : Cpu} (h : SeedInputs s) :
    Material s (materialState s) := by
  have pad : SeedPadded (scalarState s) (secondState s) := pad_effect _ h.scalars.live
  have emit : SeedWrite.Written (secondState s) (thirdState s) := SeedWrite.emit_effect _ pad.live
  exact material_placed h.key h.scalars pad emit (key_copy_effect _ emit.live)

structure Initialized (base : BitVec 64) (s t : Cpu) : Prop where
  frame : SigningFrame (byteView t.mem) (s.regs.get .rsp) (limbs s).value (hashed s)
  nonce : MacState (byteView t.mem) (s.regs.get .rsp) k0 v0
    (seedMaterial (digestAt (byteView s.mem) (s.regs.get .r12)) (digestAt (byteView s.mem) (s.regs.get .rsi)))
  zero : (byteView t.mem).read8 (s.regs.get .rsp + 120#64) = 0#8
  outside : ∀ q, 1000 ≤ (q - s.regs.get .rsp).toNat → (byteView t.mem).cells q = (byteView s.mem).cells q
  perm : (byteView t.mem).perm = (byteView s.mem).perm
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = base + 733#64
  live : t.ms = none
  output : t.regs.get .r14 = s.regs.get .r14
  pool : t.regs.get .r15 = s.regs.get .r15

theorem initialize_signer {s : Cpu} {base : BitVec 64} (h : SeedInputs s)
    (pc : s.rip = base + 117#64)
    (pool : s.regs.get .r15 = primePool base + 104#64)
    (apart : TableApart (s.regs.get .rsp) (primePool base))
    (table : SourceTable (byteView s.mem) (primePool base)) :
    Initialized base s (initialState s) := by
  have e := material_effect h
  have c : ConstantsReady base (materialState s) (initialState s) :=
    constants_effect (by rw [e.pc,pc,BitVec.add_assoc];rfl) (e.pool.trans pool)
      e.live (by rw [e.stack];exact apart)
  obtain ⟨n,loads,mem⟩ := c.loads
  rw [e.stack] at loads mem
  obtain ⟨frame,nonce,zero,perm,outside⟩ := e.placed.ready apart table loads true mem
  exact ⟨frame,nonce,zero rfl,outside,perm,c.stack.trans e.stack,c.pc,c.live,
    c.output.trans e.output,c.pool.trans e.pool⟩

end Crypto.Secp256k1.Sign.X86_64
