import Proofs.P256ECDH.RISCVMulInvocation

namespace Crypto.P256.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.P256.PointLoad.RISCV64 (stackAt inputAt outputAt tableAt)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

structure LoadStarted (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = loadBase base
  link : t.reg 1 = base + 42#64
  input : t.reg 9 = s.reg 11
  output : t.reg 18 = s.reg 12
  peer : t.reg 10 = s.reg 10
  target : t.reg 11 = s.reg 2 - 400#64 + 32#64
  sp : t.reg 2 = s.reg 2 - 400#64
  mem : t.mem = (saved s).mem

set_option linter.unusedSimpArgs false in
private theorem start_aux {base : Addr} {s t u : CPU} (pc : s.pc = base)
    (f : SavedFrame s t) (p : Pointers t u) (m : t.mem = (saved s).mem) :
    LoadStarted base s (execute [callLoad] u) := by
  constructor <;> simp (config := {decide := true}) [callLoad,execute,Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.aesCall,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.put,CPU.advance,loadBase,ECDHImage.RISCV64.loadTarget,
    p.pc,p.sp,p.mem,p.peer,p.target,p.input,p.output,f.pc,f.stack,f.input,f.output,f.shared,m,pc,BitVec.add_assoc]
  · exact p.input.trans f.output
  · exact p.output.trans f.shared
  · exact p.peer.trans f.input
  · exact p.target.trans (congrArg (· + 32#64) f.stack)
  · exact p.sp.trans f.stack

theorem load_started {base : Addr} {s : CPU} (c : Initial base s) : LoadStarted base s (loadStart s) := by
  have start : loadStart s = execute [callLoad] (pointed s) := by
    simp only [loadStart,entryCode,pointed,saved,execute,List.foldl_append]
  rw [start]
  exact start_aux c.pc (save_effect s) (pointer_effect (saved s)) rfl

theorem load_regions {base : Addr} {s : CPU} (c : Initial base s) :
    stackAt (loadStart s) = regionSlice (frame s) 720 272 ∧
    outputAt (loadStart s) = regionSlice (frame s) 1024 96 ∧
    inputAt (loadStart s) = peerInput s ∧
    tableAt (loadBase base) = regionSlice (constants base) 0 304 := by
  have e := load_started c
  refine ⟨?_,?_,?_,?_⟩
  · unfold stackAt regionSlice frame stackRegion
    rw [e.sp]
    apply congrArg (fun z => (⟨z,272⟩ : Crypto.Baseline.Region))
    bv_omega
  · unfold outputAt
    rw [e.target,← e.sp]
    exact congrArg (fun z => (⟨z,96⟩ : Crypto.Baseline.Region)) (local_base e.sp 32).symm
  · unfold inputAt peerInput
    rw [e.peer]; rfl
  · simp [tableAt,loadBase,constants,regionSlice,ECDHImage.RISCV64.loadTarget,BitVec.add_assoc]

theorem key_same {base : Addr} {s : CPU} (c : Initial base s) :
    initialKey (loadStart s) = initialKey s := by
  unfold initialKey
  change PointLoad.bytesAt _ ((loadStart s).reg 10) = PointLoad.bytesAt _ (s.reg 10)
  rw [(load_started c).peer,(load_started c).mem]
  have eq : AES128GHASH.RV64.octets (saved s).mem (s.reg 10) 65 =
      AES128GHASH.RV64.octets s.mem (s.reg 10) 65 := by
    unfold AES128GHASH.RV64.octets
    apply List.map_congr_left
    intro i hi
    have h := Crypto.ARM64.Imported.caller_region_contains_offset (peerInput s) c.peerRead.valid i
      (List.mem_range.mp hi)
    have held := saved_outside c _ (fun hit => c.framePeer _ ⟨hit,h⟩)
    exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)
  simp only [PointLoad.bytesAt,eq]

end Crypto.P256.ECDH.RISCV64
