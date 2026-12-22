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

theorem constants_public {s t : Cpu} (pc0 : s.rip = t.rip) (sp0 : s.regs.get .rsp = t.regs.get .rsp)
    (pool0 : s.regs.get .r15 = t.regs.get .r15) (hs : s.ms = none) (ht : t.ms = none) :
    parentTrace constantsCode s = parentTrace constantsCode t := by
  have e0 := one_public pc0 sp0 hs ht
  have s0 : OneReady s (phase1 s) :=
    one_effect s hs
  have t0 : OneReady t (phase1 t) :=
    one_effect t ht
  have pc1 : (phase1 s).rip = (phase1 t).rip := by rw [s0.pc,t0.pc,pc0]
  have sp1 := s0.stack.trans (sp0.trans t0.stack.symm)
  have pool1 : (phase1 s).regs.get .r15 = (phase1 t).regs.get .r15 := by
    rw [s0.regs,t0.regs,pool0]
  have e1 := literal_public .square pc1 sp1 pool1
    (by intro h; cases h) s0.live t0.live
  have s1 : LiteralLoaded .square (phase1 s) (phase2 s) :=
    literal_effect .square (phase1 s) s0.live
  have t1 : LiteralLoaded .square (phase1 t) (phase2 t) :=
    literal_effect .square (phase1 t) t0.live
  have pc2 : (phase2 s).rip = (phase2 t).rip := by rw [s1.pc,t1.pc,pc1]
  have sp2 := s1.stack.trans (sp1.trans t1.stack.symm)
  have pool2 : (phase2 s).regs.get .r15 = (phase2 t).regs.get .r15 := by
    exact (s1.saved .r15 (by decide) (by decide)).trans (pool1.trans (t1.saved .r15 (by decide) (by decide)).symm)
  have e2 := literal_public .x pc2 sp2 pool2
    (by intro h; cases h) s1.live t1.live
  have s2 : LiteralLoaded .x (phase2 s) (phase3 s) :=
    literal_effect .x (phase2 s) s1.live
  have t2 : LiteralLoaded .x (phase2 t) (phase3 t) :=
    literal_effect .x (phase2 t) t1.live
  have pc3 : (phase3 s).rip = (phase3 t).rip := by rw [s2.pc,t2.pc,pc2]
  have sp3 := s2.stack.trans (sp2.trans t2.stack.symm)
  have pool3 : (phase3 s).regs.get .r15 = (phase3 t).regs.get .r15 := by
    exact (s2.saved .r15 (by decide) (by decide)).trans (pool2.trans (t2.saved .r15 (by decide) (by decide)).symm)
  have e3 := literal_public .y pc3 sp3 pool3
    (by
      intro _
      rw [s2.next rfl,t2.next rfl]
      simp [literalBase,pc2]) s2.live t2.live
  have s3 : LiteralLoaded .y (phase3 s) (phase4 s) :=
    literal_effect .y (phase3 s) s2.live
  have t3 : LiteralLoaded .y (phase3 t) (phase4 t) :=
    literal_effect .y (phase3 t) t2.live
  have pc4 : (phase4 s).rip = (phase4 t).rip := by rw [s3.pc,t3.pc,pc3]
  have sp4 := s3.stack.trans (sp3.trans t3.stack.symm)
  have pool4 : (phase4 s).regs.get .r15 = (phase4 t).regs.get .r15 := by
    exact (s3.saved .r15 (by decide) (by decide)).trans (pool3.trans (t3.saved .r15 (by decide) (by decide)).symm)
  have e4 := literal_public .z pc4 sp4 pool4
    (by intro h; cases h) s3.live t3.live
  have s4 : LiteralLoaded .z (phase4 s) (phase5 s) :=
    literal_effect .z (phase4 s) s3.live
  have t4 : LiteralLoaded .z (phase4 t) (phase5 t) :=
    literal_effect .z (phase4 t) t3.live
  have pc5 : (phase5 s).rip = (phase5 t).rip := by rw [s4.pc,t4.pc,pc4]
  have sp5 := s4.stack.trans (sp4.trans t4.stack.symm)
  have e5 := init_header_public pc5 sp5 s4.live t4.live
  simp only [constantsCode,trace_append,execute_append]
  unfold phase5 phase4 phase3 phase2 phase1 at e5
  unfold phase4 phase3 phase2 phase1 at e4
  unfold phase3 phase2 phase1 at e3
  unfold phase2 phase1 at e2
  unfold phase1 at e1
  rw [e0,e1,e2,e3,e4,e5]

end Crypto.Secp256k1.Sign.X86_64
