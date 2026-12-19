import Proofs.Secp256k1Sign.X86ExitCode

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

def accesses (write : Bool) (p : Val) : List DataAccess :=
  [⟨write,p,8⟩,⟨write,p + 8#64,8⟩,⟨write,p + 16#64,8⟩,⟨write,p + 24#64,8⟩]

def Allowed (a : Authority) (write : Bool) (p : Val) :=
  ∀ i : Fin 4, DataPermitted a ⟨write,p + BitVec.ofNat 64 (8 * i.val),8⟩

theorem Allowed.granted {a : Authority} {w : Bool} {p : Val} (h : Allowed a w p) :
    ∀ event ∈ accesses w p, DataPermitted a event := by
  intro event m
  simp only [accesses,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · simpa using h 0
  · exact h 1
  · exact h 2
  · exact h 3

structure ExitAccess (a : Authority) (s : Cpu) : Prop where
  rx : Allowed a false (s.regs.get .rsp + 128#64)
  ry : Allowed a false (s.regs.get .rsp + 160#64)
  pool : Allowed a false (s.regs.get .r15)
  wx : Allowed a true (s.regs.get .r14)
  wy : Allowed a true (s.regs.get .r14 + 32#64)

theorem exhaustion_data (a : Authority) (s : Cpu) : DataGrants a exhaustion s := by
  apply DataGrants.of_legacy (by decide +kernel)
  apply data_grants_of_events (show dataEvents exhaustion s = some [] from rfl)
  simp

private theorem recovery_data (s : Cpu) (live : s.ms = none) :
    dataEvents recovery s = some (accesses false (s.regs.get .rsp + 128#64) ++ accesses false (s.regs.get .r15)) := by
  simp (config := {decide := true}) [recovery,fetchWords,compareModulus,compareWord,overflow,accesses,
    dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_ne,BitVec.add_assoc]

theorem recovery_grants {a : Authority} {s : Cpu} (h : ExitAccess a s) (live : s.ms = none) :
    DataGrants a recovery s := by
  apply DataGrants.of_legacy (by decide +kernel)
  apply data_grants_of_events (recovery_data _ live)
  intro event m
  exact (List.mem_append.mp m).elim (h.rx.granted event) (h.pool.granted event)

private theorem emit_data (b : Bool) (s : Cpu) (live : s.ms = none) :
    dataEvents (emit b) s = some (accesses true (target b s)) := by
  cases b <;> simp (config := {decide := true}) [emit,emitWord,target,accesses,dataEvents,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setRip,
    Regs.get_set_ne,BitVec.add_assoc]

private theorem fetch_data (s : Cpu) (live : s.ms = none) :
    dataEvents (fetchWords 160) s = some (accesses false (s.regs.get .rsp + 160#64)) := by
  simp (config := {decide := true}) [fetchWords,loadWord,accesses,dataEvents,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Regs.get_set_ne,BitVec.add_assoc]

private theorem low_data (s : Cpu) (live : s.ms = none) :
    dataEvents normalize s = some (accesses false (s.regs.get .r15)) := by
  simp (config := {decide := true}) [normalize,negateScalar,compareScalar,chooseLow,accesses,
    dataEvents,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Regs.get_set_ne,BitVec.add_assoc]

attribute [local irreducible] runOps

theorem success_grants {a : Authority} {s : Cpu} (h : ExitAccess a s) (w : CanWrite s) :
    DataGrants a success s := by
  obtain ⟨i,j,k,l,_⟩ := phases s w
  simp only [success,data_grants_append,execute_append]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply DataGrants.of_legacy (by decide +kernel)
    exact data_grants_of_events (emit_data false s w.live) h.wx.granted
  · apply DataGrants.of_legacy (by decide +kernel)
    apply data_grants_of_events (fetch_data _ i.live)
    rw [i.saved _ (by decide)]
    exact h.ry.granted
  · apply DataGrants.of_legacy (by decide +kernel)
    apply data_grants_of_events (low_data _ j.live)
    rw [j.saved _ (by decide) (by decide) (by decide) (by decide),i.saved _ (by decide)]
    exact h.pool.granted
  · apply DataGrants.of_legacy (by decide +kernel)
    apply data_grants_of_events (emit_data true _ k.live)
    simpa (config := {decide := true}) [target,k.regs,j.saved,i.saved] using h.wy.granted
  · apply DataGrants.of_legacy (by decide +kernel)
    apply data_grants_of_events (show dataEvents okCode (second s) = some [] from rfl)
    simp

end Crypto.Secp256k1.Sign.X86_64
