// node site/check.mjs _site (see harness.mjs)
import { check } from "./harness.mjs";

await check(process.argv[2] || "_site", async (page, name, assert) => {
  const said = page.locator("#said"), area = page.locator("#src textarea");
  for (const value of ["1", "2", "3", "4", "5", "6", "7", "8", "9", "10"]) {
    await page.selectOption("#pick", value);
    assert.match(await said.textContent(), /lines of COBOL in/, `program ${value}`);
  }
  await page.selectOption("#pick", "4");
  const good = await area.inputValue();
  await area.fill(good.replace(/ +WHEN TRIANGLE\n.*\n.*\n/, ""));
  await page.waitForSelector("#said.bad");
  assert.match(await said.textContent(), /not exhaustive: no WHEN for TRIANGLE/);
  await page.selectOption("#pick", "6");
  await page.locator("#view").click();
  assert.match(await page.locator("#out").textContent(), /TOTAL PIC 9\(5\)V99 can't hold/);
  await page.locator("#view").click();
  assert.match(await page.locator("#out").textContent(), /1 not proved/);
  await page.selectOption("#pick", "0");
  await page.locator("#view").click();
  assert.match(await page.locator("#out").textContent(), /consumer is done/);
  await page.locator("#view").click();
});
