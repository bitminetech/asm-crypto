import Proofs.Secp256k1Sign.X86SeedRead

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Baseline (Authority)
open ECDH.X86_64 (DataGrants data_grants_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (dataEvents DataPermitted data_grants_of_events localAccesses loadWord execute_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000


def copyData (p q : Val) : List DataAccess :=
  [⟨false,p,8⟩,⟨true,q,8⟩,⟨false,p+8#64,8⟩,⟨true,q+8#64,8⟩,
   ⟨false,p+16#64,8⟩,⟨true,q+16#64,8⟩,⟨false,p+24#64,8⟩,⟨true,q+24#64,8⟩]

theorem copy_allowed {a p q} (read : Allowed a false p) (write : Allowed a true q) :
    ∀ event ∈ copyData p q, DataPermitted a event := by
  intro event h
  have hit : event ∈ accesses false p ∨ event ∈ accesses true q := by
    simp only [copyData,accesses,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  exact hit.elim (read.granted event) (write.granted event)

structure SeedWrites (a : Authority) (sp : Val) : Prop where
  grant : ∀ off len : Nat, off + len ≤ 1000 → DataPermitted a ⟨true,sp + BitVec.ofNat 64 off,len⟩

variable {a : Authority} {s : Cpu} {fast os base}

theorem SeedWrites.block {sp} (h : SeedWrites a sp) (off : Nat) (bound : off + 32 ≤ 1000) :
    Allowed a true (sp + BitVec.ofNat 64 off) := by
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.grant _ 8 (by omega)

theorem SeedRead.writes (h : SeedRead fast os base a s) : SeedWrites a (s.regs.get .rsp) := by
  have w := h.context.scalar.point.mul.window
  have p := (w.permit (w.toSpace.slot 0 1000 (Nat.le_refl 1000))).2
  constructor
  intro off len fit
  have wr := Crypto.P256.PointLoad.X86_64.permits_write p off len fit
  simpa only [slotAt,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using wr

theorem digest_store_grants (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp)) :
    DataGrants a (storeWords 456) s := by
  have events : dataEvents (storeWords 456) s = some (accesses true (s.regs.get .rsp + 456#64)) := by
    simp (config := {decide := true}) [storeWords,accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setRip,
      BitVec.add_assoc]
  apply DataGrants.of_legacy (by decide +kernel)
  exact data_grants_of_events events ((w.block 456 (by decide)).granted)

theorem write_seed_grants (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp)) :
    DataGrants a SeedWrite.emit s := by
  have events : dataEvents SeedWrite.emit s = some (accesses true (s.regs.get .rsp + 153#64)) := by
    simp (config := {decide := true}) [SeedWrite.emit,SeedWrite.emitWord,accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy (by decide +kernel)
  exact data_grants_of_events events ((w.block 153 (by decide)).granted)

theorem key_copy_grants (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp))
    (read : Allowed a false (s.regs.get .r12)) :
    DataGrants a copyKey s := by
  have events : dataEvents copyKey s = some (copyData (s.regs.get .r12) (s.regs.get .rsp + 121#64)) := by
    simp (config := {decide := true}) [copyKey,copyData,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy (by decide +kernel)
  exact data_grants_of_events events (copy_allowed read (w.block 121 (by decide)))

theorem one_grants (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp)) :
    DataGrants a storeOne s := by
  have events : dataEvents storeOne s = some (accesses true (s.regs.get .rsp + 936#64)) := by
    simp (config := {decide := true}) [storeOne,accesses,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,
      BitVec.add_assoc]
  apply DataGrants.of_legacy (by decide +kernel)
  exact data_grants_of_events events ((w.block 936 (by decide)).granted)

theorem pad_grants (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp)) :
    DataGrants a seedPad s := by
  have events : dataEvents seedPad s = some ([⟨true,s.regs.get .rsp + 184#64,8⟩]) := by
    simp (config := {decide := true}) [seedPad,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne]
  apply DataGrants.of_legacy (by decide +kernel)
  exact data_grants_of_events events (by
    intro event he; rw [List.mem_singleton.mp he]; exact w.grant 184 8 (by decide))

theorem literal_grants (j : Literal) (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp))
    (read : Allowed a false (literalPtr s j)) :
    DataGrants a (loadLiteral j) s := by
  have events : dataEvents (loadLiteral j) s =
      some (copyData (literalPtr s j) (s.regs.get .rsp + j.slot)) := by
    cases j <;> simp (config := {decide := true}) [loadLiteral,literalPtr,literalBase,Literal.delta,
      Literal.src,Literal.slot,Literal.dst,copyData,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy (by cases j <;> decide +kernel)
  exact data_grants_of_events events (copy_allowed read (w.block j.dst (by cases j <;> decide)))

theorem header_grants (live : s.ms = none) (w : SeedWrites a (s.regs.get .rsp)) :
    DataGrants a initHeader s := by
  have events : dataEvents initHeader s = some
      [⟨true,s.regs.get .rsp,8⟩,⟨true,s.regs.get .rsp + 8#64,8⟩,⟨true,s.regs.get .rsp + 16#64,8⟩,
       ⟨true,s.regs.get .rsp + 24#64,8⟩,⟨true,s.regs.get .rsp + 32#64,8⟩,⟨true,s.regs.get .rsp + 40#64,8⟩,
       ⟨true,s.regs.get .rsp + 48#64,8⟩,⟨true,s.regs.get .rsp + 64#64,8⟩,⟨true,s.regs.get .rsp + 72#64,8⟩,
       ⟨true,s.regs.get .rsp + 88#64,8⟩,⟨true,s.regs.get .rsp + 96#64,8⟩,⟨true,s.regs.get .rsp + 104#64,8⟩,
       ⟨true,s.regs.get .rsp + 112#64,8⟩,⟨true,s.regs.get .rsp + 120#64,1⟩] := by
    simp (config := {decide := true}) [initHeader,dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,
      Cpu.stopped,live,Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,
      Regs.get_set_ne,BitVec.add_assoc]
  apply DataGrants.of_legacy (by decide +kernel)
  apply data_grants_of_events events
  intro event hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using w.grant 0 8 (by decide)
  · exact w.grant 8 8 (by decide)
  · exact w.grant 16 8 (by decide)
  · exact w.grant 24 8 (by decide)
  · exact w.grant 32 8 (by decide)
  · exact w.grant 40 8 (by decide)
  · exact w.grant 48 8 (by decide)
  · exact w.grant 64 8 (by decide)
  · exact w.grant 72 8 (by decide)
  · exact w.grant 88 8 (by decide)
  · exact w.grant 96 8 (by decide)
  · exact w.grant 104 8 (by decide)
  · exact w.grant 112 8 (by decide)
  · exact w.grant 120 1 (by decide)

end Crypto.Secp256k1.Sign.X86_64
