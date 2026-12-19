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

theorem constants_public {s t : State} (pc0 : s.pc = t.pc) (sp0 : s.sp = t.sp)
    (pool0 : s.readReg64 .x26 = t.readReg64 .x26) (hs : ConstantAccess s) (ht : ConstantAccess t) :
    decodedEvents constantsCode s = decodedEvents constantsCode t := by
  have e0 := one_public pc0 sp0 hs.one ht.one
  have s0 : OneReady s (phase1 s) :=
    one_effect s hs.one
  have t0 : OneReady t (phase1 t) :=
    one_effect t ht.one
  have pc1 : (phase1 s).pc = (phase1 t).pc := by rw [s0.pc,t0.pc,pc0]
  have sp1 := s0.stack.trans (sp0.trans t0.stack.symm)
  have pool1 : (phase1 s).readReg64 .x26 = (phase1 t).readReg64 .x26 := by
    exact (s0.saved 26 (by decide)).trans (pool0.trans (t0.saved 26 (by decide)).symm)
  have e1 := literal_public .square pc1 sp1 pool1
    (by intro h; cases h) hs.r0 ht.r0 hs.w0 ht.w0
  have s1 : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square (phase1 s) hs.r0 hs.w0
  have t1 : LiteralLoaded .square (phase1 t) (phase2 t) :=
    literal_effect .square (phase1 t) ht.r0 ht.w0
  have pc2 : (phase2 s).pc = (phase2 t).pc := by rw [s1.pc,t1.pc,pc1]
  have sp2 := s1.stack.trans (sp1.trans t1.stack.symm)
  have pool2 : (phase2 s).readReg64 .x26 = (phase2 t).readReg64 .x26 := by
    exact (s1.saved 26 (by decide)).trans (pool1.trans (t1.saved 26 (by decide)).symm)
  have e2 := literal_public .x pc2 sp2 pool2
    (by intro h; cases h) hs.r1 ht.r1 hs.w1 ht.w1
  have s2 : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x (phase2 s) hs.r1 hs.w1
  have t2 : LiteralLoaded .x (phase2 t) (phase3 t) :=
    literal_effect .x (phase2 t) ht.r1 ht.w1
  have pc3 : (phase3 s).pc = (phase3 t).pc := by rw [s2.pc,t2.pc,pc2]
  have sp3 := s2.stack.trans (sp2.trans t2.stack.symm)
  have pool3 : (phase3 s).readReg64 .x26 = (phase3 t).readReg64 .x26 := by
    exact (s2.saved 26 (by decide)).trans (pool2.trans (t2.saved 26 (by decide)).symm)
  have e3 := literal_public .y pc3 sp3 pool3
    (by
      intro _
      rw [s2.next rfl,t2.next rfl]
      simp [literalBase,pc2]) hs.r2 ht.r2 hs.w2 ht.w2
  have s3 : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y (phase3 s) hs.r2 hs.w2
  have t3 : LiteralLoaded .y (phase3 t) (phase4 t) :=
    literal_effect .y (phase3 t) ht.r2 ht.w2
  have pc4 : (phase4 s).pc = (phase4 t).pc := by rw [s3.pc,t3.pc,pc3]
  have sp4 := s3.stack.trans (sp3.trans t3.stack.symm)
  have pool4 : (phase4 s).readReg64 .x26 = (phase4 t).readReg64 .x26 := by
    exact (s3.saved 26 (by decide)).trans (pool3.trans (t3.saved 26 (by decide)).symm)
  have e4 := literal_public .z pc4 sp4 pool4
    (by intro h; cases h) hs.r3 ht.r3 hs.w3 ht.w3
  have s4 : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z (phase4 s) hs.r3 hs.w3
  have t4 : LiteralLoaded .z (phase4 t) (phase5 t) :=
    literal_effect .z (phase4 t) ht.r3 ht.w3
  have pc5 : (phase5 s).pc = (phase5 t).pc := by rw [s4.pc,t4.pc,pc4]
  have sp5 := s4.stack.trans (sp4.trans t4.stack.symm)
  have e5 := init_header_public pc5 sp5 hs.init ht.init
  simp only [constantsCode,decodedEvents_append,run_append]
  unfold phase5 phase4 phase3 phase2 phase1 at e5
  unfold phase4 phase3 phase2 phase1 at e4
  unfold phase3 phase2 phase1 at e3
  unfold phase2 phase1 at e2
  unfold phase1 at e1
  rw [e0,e1,e2,e3,e4,e5]

end Crypto.Secp256k1.Sign.ARM64
