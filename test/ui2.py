from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    b=p.chromium.launch(executable_path='/usr/bin/google-chrome',args=['--no-sandbox']); pg=b.new_page(viewport={'width':1360,'height':820})
    errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)))
    pg.goto('file:///home/claude/gc/dist/index.html'); pg.wait_for_timeout(400)
    rows=lambda: pg.evaluate("__gc.state.rows.map(r=>r.type+':'+(r.latex??r.text??JSON.stringify(r.cols&&r.cols.map(c=>[c.latex,c.cells]))))")
    # note conversion
    pg.keyboard.type('"'); pg.keyboard.type('hello note'); pg.keyboard.press('Enter'); pg.keyboard.type('y=mx+b')
    pg.wait_for_timeout(100); print(rows())
    # add table via menu
    pg.click('#addBtn'); pg.click('#addMenu [data-t="table"]'); pg.wait_for_timeout(100)
    pg.keyboard.press('Enter')  # header x1 -> first cell
    for v in ['1','2','3']:
        pg.keyboard.type(v); pg.keyboard.press('Enter')
    pg.wait_for_timeout(150); print(rows())
    # undo
    pg.keyboard.press('Control+z'); pg.wait_for_timeout(100); print('undo', rows())
    # style menu via right click on first expr icon with graph
    pg.evaluate("__gc.loadExample(__gc.EXAMPLES[8])"); pg.wait_for_timeout(200)
    pg.locator('.row .ico').nth(1).click(button='right'); pg.wait_for_timeout(100)
    pg.screenshot(path='test/style.png')
    pg.keyboard.press('Escape')
    # drag point p
    pt=pg.evaluate("()=>{const V=__gc.V;const r=document.getElementById('cv').getBoundingClientRect();const x=1.5,y=x**3/4-2*x;return [r.left+r.width/2+(x-V.cx)*V.kx,r.top+r.height/2-(y-V.cy)*V.ky]}")
    pg.mouse.move(*pt); pg.mouse.down(); pg.mouse.move(pt[0]+100,pt[1],steps=5); pg.mouse.up(); pg.wait_for_timeout(100)
    print('after drag', rows()[2])
    # trace on curve
    pt=pg.evaluate("()=>{const V=__gc.V;const r=document.getElementById('cv').getBoundingClientRect();const x=-2,y=x**3/4-2*x;return [r.left+r.width/2+(x-V.cx)*V.kx,r.top+r.height/2-(y-V.cy)*V.ky]}")
    pg.mouse.click(*pt); pg.wait_for_timeout(150); pg.screenshot(path='test/trace.png')
    # drag reorder: move row 3 to top
    g=pg.locator('.row .gut').nth(2).bounding_box(); t=pg.locator('.row .gut').nth(0).bounding_box()
    pg.mouse.move(g['x']+10,g['y']+40); pg.mouse.down(); pg.mouse.move(t['x']+10,t['y']+5,steps=8); pg.mouse.up(); pg.wait_for_timeout(100)
    print('reorder', rows()[:3])
    # settings + degrees
    pg.click('#wrench'); pg.wait_for_timeout(100); pg.screenshot(path='test/settings.png')
    print('errors', errs)
    b.close()
