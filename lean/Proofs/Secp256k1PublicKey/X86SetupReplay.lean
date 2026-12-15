import Proofs.Secp256k1PublicKey.X86PrepareMul

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.P256.PointAdd.X86_64 (CopyLayout copies source destination)
open Crypto.Secp256k1.PointMul.X86_64 (copy_grants)
open Crypto.P256.PointLoad.X86_64 (permits_read permits_write)
open Crypto.HMACSHA256 (regionSlice)

set_option maxRecDepth 23000
set_option maxHeartbeats 2500000

private theorem one_store {a : Authority} (s : Cpu) (r : GPR) (off : Val) (n : Nat)
    (grant : DataPermitted a ⟨true, s.regs.get .rsp + off, 8⟩) :
    DataGrants a [⟨.mov .q (.mem (fromReg .rsp off)) (.reg r), n⟩] s := by
  refine ⟨⟨[⟨true, s.regs.get .rsp + off, 8⟩], ?_, ?_⟩, trivial⟩
  · simp [observes, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  · intro acc member
    have same : acc = ⟨true, s.regs.get .rsp + off, 8⟩ := List.mem_singleton.mp member
    subst acc
    exact grant

private theorem scalar_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (grant : ∀ i < 4, DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (8 * i), 8⟩) :
    DataGrants a storeScalar s := by
  let a₁ := {s with mem := s.mem.writeSize .q (s.regs.get .rsp + 0#64) (s.regs.get .r8), rip := s.rip + 4#64}
  let a₂ := {a₁ with mem := a₁.mem.writeSize .q (s.regs.get .rsp + 8#64) (s.regs.get .r9), rip := a₁.rip + 5#64}
  let a₃ := {a₂ with mem := a₂.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .r10), rip := a₂.rip + 5#64}
  change DataGrants a ([⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩] ++
    ([⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩] ++
    ([⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩] ++
    [⟨.mov .q (.mem (fromReg .rsp 24)) (.reg .r11), 5⟩]))) s
  rw [data_grants_append]
  refine ⟨one_store _ _ _ _ (grant 0 (by decide)), ?_⟩
  change DataGrants a (_ ++ _) (step ⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩ s)
  rw [show step ⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩ s = a₁ from storeWord_effect s .r8 0 4 live,
    data_grants_append]
  refine ⟨one_store _ _ _ _ (grant 1 (by decide)), ?_⟩
  change DataGrants a (_ ++ _) (step ⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩ a₁)
  rw [show step ⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩ a₁ = a₂ from storeWord_effect a₁ .r9 8 5 live,
    data_grants_append]
  refine ⟨one_store _ _ _ _ (grant 2 (by decide)), ?_⟩
  change DataGrants a [_] (step ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩ a₂)
  rw [show step ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩ a₂ = a₃ from storeWord_effect a₂ .r10 16 5 live]
  exact one_store _ _ _ _ (grant 3 (by decide))

private theorem locate_grants (a : Authority) (s : Cpu) (disp : Val) : DataGrants a (locate disp) s := by
  exact ⟨⟨[], rfl, by simp⟩, trivial⟩

private theorem copy_from_table {base : Val} {s : Cpu} {a : Authority} (c : Entry base a s)
    (shape : CopyLayout) (t : Cpu) (n src dst : Nat) (live : t.ms = none)
    (origin : source shape t = regionSlice (constants base) src 96)
    (into : destination shape t = regionSlice (frame s) dst 96) (fit : n ≤ 12)
    (sourceFit : src + 96 ≤ (constants base).bytes) (destFit : dst + 96 ≤ (frame s).bytes)
    (regular : (copies shape n).all ordinary = true) :
    DataGrants a (copies shape n) t := by
  apply DataGrants.of_legacy regular
  apply copy_grants shape t n live
  · intro i index
    rw [origin]
    change DataPermitted a ⟨false, (constants base).base + BitVec.ofNat 64 src + BitVec.ofNat 64 (8 * i), 8⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact permits_read c.tableRead _ _ (by omega)
  · intro i index
    rw [into]
    change DataPermitted a ⟨true, (frame s).base + BitVec.ofNat 64 dst + BitVec.ofNat 64 (8 * i), 8⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact permits_write c.stackWrite _ _ (by omega)

theorem setup_replay {base : Val} {a : Authority} {s : Cpu}
    (c : Entry base a s) (yes : valid (inputValue s) = true) :
    LinkedReplay (family base) a (tested s) (parentTrace setupMul (tested s)) (mulPrepared s) := by
  have prep := prepare_mul c yes
  have rights := c.executable .main
  have before := (entry_replay c).append (gate_replay c)
  have loaded := before.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have check : checkFragment 118 setupMul = true := by decide +kernel
  have sg : DataGrants a storeScalar (tested s) := by
    apply scalar_grants (native_gate c).live
    intro i index
    rw [local_address prep.scalarSP]
    exact permits_write c.stackWrite _ _ (by change 920 + 8 * i + 8 ≤ 1264; omega)
  have gg := copy_from_table c copyGenerator (generatorLocated s) 8 208 952 prep.generator.live
    prep.generatorSource prep.generatorDest (by decide) (by change 304 ≤ 368; decide)
    (by change 1048 ≤ 1264; decide) (by decide +kernel)
  have ug := copy_from_table c copyUnit (unitLocated s) 4 40 1016 prep.modulus.live
    prep.unitSource prep.unitDest (by decide) (by change 136 ≤ 368; decide)
    (by change 1112 ≤ 1264; decide) (by decide +kernel)
  have grants : DataGrants a setupMul (tested s) := by
    simp only [setupMul, data_grants_append, Crypto.Poly1305.X86_64.execute_append]
    exact ⟨⟨⟨⟨sg, locate_grants _ _ _⟩, gg⟩, locate_grants _ _ _⟩, ug⟩
  have path := fragment_replay check (accepted_pc c yes) loaded rights grants (setup_native_shape s ▸ prep.live)
  rwa [setup_native_shape] at path

end Crypto.Secp256k1.PublicKey.X86_64
