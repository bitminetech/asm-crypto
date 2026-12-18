import Proofs.BlsXmd.ARMHeader
import Proofs.ARM64.LinkedExecution

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted Replay localInstruction)
open Crypto.ChaCha20.ARM64 (execute)

def shaBase (image : Image) (base : Address) := base + BitVec.ofInt 64 image.artifact.shaDelta

def HashSite.entry (site : HashSite) (image : Image) (base : Address) (s : CPU) : CPU :=
  ((packetState site s).writeReg64 .lr (addr base (site.atPC+4))).setPC (shaBase image base)

def HashSite.events (site : HashSite) (image : Image) (s : CPU) :=
  packetEvents s ++ [instructionObservation (site.call image) (packetState site s)]

variable {image : Image} {base : Address} {site : HashSite} {s : CPU}

theorem prepared_pc (pc : s.pc = addr base (site.atPC-28)) :
    (packetState site s).pc = addr base site.atPC := by
  have large : 28 ≤ site.atPC := by cases site <;> decide
  change s.pc + BitVec.ofNat 64 28 = _
  rw [pc,addr,BitVec.add_assoc,← BitVec.ofNat_add,Nat.sub_add_cancel large]
  rfl

theorem enter_sha (image : Image) (pc : s.pc = addr base (site.atPC-28)) :
    execute (site.call image) (packetState site s) = site.entry image base s := by
  have link : (packetState site s).pc + 4#64 = addr base (site.atPC+4) := by
    rw [prepared_pc pc,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]
  have target : (packetState site s).pc +
      BitVec.ofInt 64 (image.artifact.shaDelta - (site.atPC : Int)) = shaBase image base := by
    rw [prepared_pc pc,addr,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    rw [show (site.atPC : Int) + (image.artifact.shaDelta - (site.atPC : Int)) =
      image.artifact.shaDelta by omega]
    rfl
  change ((packetState site s).writeReg64 .lr ((packetState site s).pc+4#64)).setPC _ = _
  rw [link,target]
  rfl

structure HeaderRights (s : CPU) : Prop where
  size : s.mem.canWrite (s.readReg64 .x22+336#64) 8 = true
  offset : s.mem.canWrite (s.readReg64 .x22+344#64) 8 = true
  count : s.mem.canWrite (s.readReg64 .x22+352#64) 8 = true

variable {α : Type} {text : α → Program} {worker : α}

theorem worker_link {t : CPU} {code : List Instr} {events : List InstructionObservation}
    (binding : text worker = programAt (routine image) base)
    (path : Replay (programAt (routine image) base) s code events t)
    (allowed : code.all localInstruction = true) :
    LinkedExecution text s events t := by
  rw [← binding] at path
  exact replay_linked path allowed

theorem linked_hash_call (binding : text worker = programAt (routine image) base)
    (pc : s.pc = addr base (site.atPC-28))
    (loaded : (programAt (routine image) base).CodeLoaded s.mem)
    (live : s.status = .Running) (access : HeaderRights s) :
    LinkedExecution text s (site.events image s) (site.entry image base s) := by
  obtain ⟨a,b,c⟩ := access
  have valid := (hash_exact image site).1
  have steps := fragment valid pc loaded (by rw [packet_step site s a b c];exact live)
  rw [packet_step site s a b c,packet_events site s a b c] at steps
  have setup := worker_link binding steps (checkStraightLine_permitted valid)
  have small : site.atPC < 2^64 := by cases site <;> decide
  have fetch : (programAt (routine image) base).fetch (packetState site s).pc =
      some (site.call image) := by
    change (((programAt (routine image) base).readWordOff
      ((packetState site s).pc-base).toNat).bind Arm64.decode) = _
    rw [prepared_pc pc,addr,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    exact (hash_exact image site).2
  have mem := loaded_fetch_of_fetch (setup.keeps_code loaded) fetch
  rw [← binding] at fetch mem
  have jump := enter_sha image pc
  have path : LinkedExecution text (packetState site s)
      [instructionObservation (site.call image) (packetState site s)] (site.entry image base s) :=
    jump ▸ LinkedExecution.step (imageAt := text) (routine := worker)
      (.call _) (show (packetState site s).status = .Running from live) fetch mem
      (.nil _ ((congrArg Arm64.State.status jump).trans live))
  exact setup.append path

#print axioms prepared_pc
#print axioms enter_sha
#print axioms worker_link
#print axioms linked_hash_call

end Crypto.BlsXmd.ARM64
