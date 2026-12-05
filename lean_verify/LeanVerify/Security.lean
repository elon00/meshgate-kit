import LeanVerify.Invariants
namespace LeanVerify
theorem meshgate_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : meshgate_kitMint st amt val = none := by
  simp [meshgate_kitMint, hLock]

theorem meshgate_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * meshgate_kitUnitCostWei) : meshgate_kitMint st amt val = none := by
  unfold meshgate_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem meshgate_kit_zero_owner_rejected (st : ContractState) :
    meshgate_kitAcceptOwner st 0 = none := by
  simp [meshgate_kitAcceptOwner]
end LeanVerify
