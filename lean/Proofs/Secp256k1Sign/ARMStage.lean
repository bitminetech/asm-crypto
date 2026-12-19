import Proofs.Secp256k1Sign.ARMDrawing
import Proofs.Secp256k1Sign.ARMStore
import Proofs.Secp256k1Sign.Stored
import Proofs.Secp256k1Sign.Pick

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.Secp256k1.PublicKey (orderWords valid)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads run_append)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

def nonceValue (s : State) := digestValue (digestAt s.mem (s.sp + 88#64))

structure Drawn (s t : State) : Prop where
  value : (limbs t).value = (operand (nonceValue s)).val
  memory : t.mem = s.mem
  flag : t.readReg64 .x22 = bit64 (valid (nonceValue s))
  pc : t.pc = s.pc + 88#64
  stack : t.sp = s.sp
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18
  output : t.readReg64 .x21 = s.readReg64 .x21
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26

attribute [local irreducible] runDecoded

theorem draw_effect (s : State) (h : Ready s) (v : Reads s.mem (s.sp + 88#64)) :
    Drawn s (runDecoded drawCode s) := by
  let u := runDecoded ([pointToV] ++ loadInput .nonce) s
  have addr : (pointing s).readReg64 Source.nonce.base = s.sp + 88#64 := by
    simp (config := {decide := true}) [pointing, Source.base, State.readReg64, State.writeReg64,
      State.setPC, RegFile.read, RegFile.write]
  have shape : u = loaded .nonce (pointing s) := by
    unfold u
    rw [run_append,point_effect,load_effect .nonce _ (by rw [addr];exact v)]
  have p : u.pc = s.pc + 28#64 := by
    rw [shape]
    change s.pc + 4#64 + 24#64 = _
    rw [BitVec.add_assoc]; rfl
  have sp : u.sp = s.sp := by rw [shape];rfl
  have r : Ready u := by
    have n : loadAt u = loadAt s := by
      rw [shape,loaded_order]
      simp (config := {decide := true}) [loadAt,pointing,State.readReg64,State.writeReg64,
        State.setPC,RegFile.read,RegFile.write]
    have mem : u.mem = s.mem := by rw [shape];rfl
    exact ⟨by rw [shape];exact h.live,by rw [n,mem];exact h.readable,by rw [n,mem];exact h.table⟩
  have pick := nonce_effect u r.readable r.table
  have value : (limbs u).value = nonceValue s := by
    rw [shape,loaded_limbs,addr,digest_words_value]; rfl
  have seq : drawCode = ([pointToV] ++ loadInput .nonce) ++ nonce := by simp only [drawCode,drawHead,nonce,List.append_assoc]
  rw [seq,run_append]
  change Drawn s (runDecoded nonce u)
  refine ⟨?_,?_,?_,?_,pick.stack.trans sp,pick.live.trans r.live,?_,?_,?_,?_,?_⟩
  · rw [pick.words,safeWords_value,value]
  · rw [pick.memory,shape]; rfl
  · rw [pick.flag,value]; rfl
  · rw [pick.pc,p,BitVec.add_assoc]; rfl
  · erw [pick.saved 18 (by decide) (by decide) (by decide),shape]
    simp (config := {decide := true}) [loaded,pointing,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]
  · erw [pick.saved 21 (by decide) (by decide) (by decide),shape]
    simp (config := {decide := true}) [loaded,pointing,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]
  · erw [pick.saved 23 (by decide) (by decide) (by decide),shape]
    simp (config := {decide := true}) [loaded,pointing,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]
  · erw [pick.saved 24 (by decide) (by decide) (by decide),shape]
    simp (config := {decide := true}) [loaded,pointing,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]
  · erw [pick.saved 26 (by decide) (by decide) (by decide),shape]
    simp (config := {decide := true}) [loaded,pointing,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write]

structure CandidateReady (s t : State) : Prop where
  stored : Stored s.mem t.mem (s.sp + 488#64) (operand (nonceValue s)).val
  flag : t.readReg64 .x22 = bit64 (valid (nonceValue s))
  pc : t.pc = s.pc + 100#64
  stack : t.sp = s.sp
  live : t.status = .Running
  platform : t.readReg64 .x18 = s.readReg64 .x18
  output : t.readReg64 .x21 = s.readReg64 .x21
  winner : t.readReg64 .x23 = s.readReg64 .x23
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26

def stageCode := drawCode ++ storeWords 488

theorem stage_effect (s : State) (h : Ready s) (v : Reads s.mem (s.sp + 88#64))
    (write : WriteBlock s.mem (s.sp + 488#64)) :
    CandidateReady s (runDecoded stageCode s) := by
  have h₁ := draw_effect s h v
  have h₂ := store_effect 488 (runDecoded drawCode s) (by rw [h₁.memory,h₁.stack]; exact write)
  rw [stageCode,run_append]
  constructor
  · have store := store_limbs h₂.memory
    rw [h₁.value,h₁.memory,h₁.stack] at store
    exact store
  · exact (h₂.saved 22 (by decide)).trans h₁.flag
  · rw [h₂.pc,h₁.pc,BitVec.add_assoc];rfl
  · exact h₂.stack.trans h₁.stack
  · exact h₂.live.trans h₁.live
  · exact (h₂.saved 18 (by decide)).trans h₁.platform
  · exact (h₂.saved 21 (by decide)).trans h₁.output
  · exact (h₂.saved 23 (by decide)).trans h₁.winner
  · exact (h₂.saved 24 (by decide)).trans h₁.counter
  · exact (h₂.saved 26 (by decide)).trans h₁.pool

end Crypto.Secp256k1.Sign.ARM64
